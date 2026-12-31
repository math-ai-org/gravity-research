"""Run the preprint's numerical and symbolic checks in isolated working directories."""

import argparse
from pathlib import Path
import subprocess
import sys
import tempfile

SCRIPTS = Path(__file__).resolve().parent / "python"
CHECKS = {
    "geometry": ("chart", "transport", "bracket", "check_constraints"),
    "exchange": ("check_canonical_exchange",),
    "microscopic": ("check_transport", "check_fisher", "check_composition", "check_probes"),
    "entanglement": ("check_entanglement", "check_dynamical_weights", "check_unitary_response",
                     "check_path_independence", "check_joint_invariance",
                     "check_clock_states", "check_cell_fluctuations"),
    "extension": ("check_momentum_balance", "check_harmonic_equations", "check_spin_extension"),
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("group", nargs="?", choices=["all", *CHECKS], default="all")
    parser.add_argument("--verbose", action="store_true", help="print individual measurements")
    args = parser.parse_args()
    count = 0
    for group, scripts in CHECKS.items():
        if args.group not in ("all", group):
            continue
        for name in scripts:
            # Keep any output files out of the source tree.
            with tempfile.TemporaryDirectory() as workdir:
                result = subprocess.run(
                    [sys.executable, "-E", "-B", "-W", "error", SCRIPTS / f"{name}.py"],
                    cwd=workdir,
                    stdout=subprocess.PIPE,
                    stderr=subprocess.STDOUT,
                    text=True,
                )
            if args.verbose or result.returncode:
                print(result.stdout, end="")
            if result.returncode:
                raise SystemExit(f"{name} failed (exit {result.returncode})")
            print(f"[{group}] {name} passed", flush=True)
            count += 1
    print(f"\nPassed {count} verification scripts.")


if __name__ == "__main__":
    main()
