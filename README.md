# On Complex Tensor Geometry of Information and Gravity

**Math-AI** · 30 December 2026 · [Project page](https://math-ai-org.github.io/gravity-research/) · [Preprint (PDF, 34 pages)](gravity.pdf)

The paper constructs a finite spin Hamiltonian for a metric coupled to a massless scalar on a three-torus. At fixed spatial resolution, the error in each decoded observable scales as $J^{-1/2}$ with the number of copies $J$. Removing the spatial cutoff then recovers the classical Einstein–scalar equations on a smooth interval of regular harmonic evolution.

## Reproducing the results

The [source guide](src/README.md) maps the numerical checks and Lean proofs to the paper.

- [Python checks](src/python/) cover the geometry, local action, spin encoding and nonlinear evolution. With Python 3.12 and the [pinned dependencies](src/requirements.txt), run `python3 src/reproduce.py --verbose` from the repository root.
- [Lean proofs](src/lean/) use the [pinned toolchain](src/lean/lean-toolchain) and Mathlib revision. Run `python3 src/lean/audit.py` to build the project and check axioms and proof dependencies.

The [Lean realization theorem](src/lean/Gravity/TorusRealization.lean) is conditional. The operator estimates for the gravitational density, the geometric variation and constraint propagation, and parts of the measurement construction still require [additional proofs](src/README.md#scope-of-the-conditional-theorem).
