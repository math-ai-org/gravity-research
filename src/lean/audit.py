"""Build Gravity, audit axioms and check proof dependencies of the limits."""
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def declarations():
    names = {}
    for path in sorted((ROOT / "Gravity").glob("*.lean")):
        stack = []
        for number, line in enumerate(path.read_text(encoding="utf8").splitlines(), 1):
            if m := re.match(r"^namespace (\S+)", line):
                stack.append(m[1])
            if m := re.match(r"^end (\S+)", line):
                require(stack.pop() == m[1], f"namespace mismatch in {path}")
            if m := re.match(r"^(?:@\[[^]]+\] )?(?:noncomputable )?(theorem|def|abbrev) (\S+)", line):
                name = ".".join([*stack, m[2]])
                require(name not in names, f"duplicate {name} at {path}:{number}")
                names[name] = m[1]
        require(not stack, f"open namespace in {path}")
    return names


def check_axioms(names, *, verbose=False):
    require(names, "No named theorems found under Gravity/")
    subprocess.run(["lake", "build"], cwd=ROOT, check=True)
    target = ROOT / ".lake" / "build" / "Audit.lean"
    target.write_text(
        "import Gravity\n" + "".join(f"#print axioms {name}\n" for name in sorted(names)),
        encoding="utf8",
    )
    result = subprocess.run(
        ["lake", "env", "lean", str(target)],
        cwd=ROOT,
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
    )
    if verbose or result.returncode:
        print(result.stdout, end="")
    require(result.returncode == 0, "axiom audit failed")
    found = set()
    for name, axioms in re.findall(
        r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
        result.stdout,
    ):
        found.add(name)
        extra = {item.strip() for item in axioms.split(",") if item.strip()} - ALLOWED
        require(not extra, f"{name} depends on {extra}")
    require(found == set(names), f"missing results: {set(names) - found}")
    count = sum(kind == "theorem" for kind in names.values())
    print(f"Checked {count} named theorems and {len(found) - count} definitions.")


if __name__ == "__main__":
    check_axioms(declarations())
    subprocess.run(["lake", "env", "lean", "ProofPaths.lean"], cwd=ROOT, check=True)
