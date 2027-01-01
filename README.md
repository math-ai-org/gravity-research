# On Complex Tensor Geometry of Information and Gravity

**Math-AI** · 30 December 2026 · [Paper (PDF, 34 pages)](gravity.pdf) · [Project page](https://math-ai-org.github.io/gravity-research/) · [Source guide](src/README.md)

We construct a family of finite spin systems in which a massless scalar field and the geometry it curves evolve together. At each spatial cutoff and copy number, **the same time-independent spin Hamiltonian works for different initial data**. The data determine the spin preparation. In the limit, the energy cost of perturbing the scalar lets us measure all ten components of the spacetime metric.

[Theorem 1.1](https://math-ai-org.github.io/gravity-research/gravity.pdf#page=2) gives convergence to the nonlinear classical equations

$$
G_{ab}=8\pi G_{\mathrm N}\left(\partial_a\phi\,\partial_b\phi-\tfrac12 g_{ab}\,g^{cd}\partial_c\phi\,\partial_d\phi\right),
\qquad \Box_g\phi=0.
$$

The initial data on the three-torus must be smooth and satisfy the Hamiltonian and momentum constraints. The theorem covers compact intervals of smooth harmonic evolution with positive lapse and positive definite spatial metric.

## How the construction works

### 1. Read spatial geometry from a complex tensor

Across a chosen cut, the accessible state is $C=\Psi\Psi^\dagger$. For full-rank states, continuity, basis covariance and additivity on independent preparations give a logarithmic spectral reading. For a graph heat kernel, $-\log C$ recovers the weighted Laplacian up to scale and an additive constant. A double commutator removes the constant, and the second moments of the edge weights give the inverse spatial metric. Relative phases in the full state encode the conjugate momentum. [§2.1 and Appendix C](https://math-ai-org.github.io/gravity-research/#tensor)

### 2. Select the local interaction

Spin singlet correlations give a Lorentzian signature on four calibrated probe directions. We assume a smooth, frame-covariant detector sensitive only to closed transports and scalar increments. Joining loops makes its curvature response linear. Nine null-direction tests fix the scalar kinetic term up to normalization. These tests apply throughout the calibrated domain.

Eliminating the auxiliary connection gives the Einstein–Hilbert action with a minimally coupled scalar, up to a boundary term.

$$
S=\int d^4x\,\sqrt{-\det g}\left(B R[g]-\tfrac12 g^{ab}\partial_a\phi\,\partial_b\phi\right).
$$

The gravitational scale $B$ remains free, with $1/(2B)=8\pi G_{\mathrm N}$. Varying the scalar term with respect to the metric gives the stress tensor in the equation above. Varying it with respect to the scalar gives the wave equation. Two boosts of a scalar wave pair independently check the tensor speed and trace coefficient in the weak-field Hamiltonian. [§§2.2–2.4 and Appendices F–I](https://math-ai-org.github.io/gravity-research/#action)

### 3. Encode the Hamiltonian and take two limits

In harmonic coordinates the ten metric components and the scalar give eleven canonical pairs. We filter their Fourier modes at cutoff $M$ and encode the pairs in spin rows. The imaginary part of the Hilbert inner product reproduces the canonical symplectic form. Quantizing the filtered Hamiltonian on averages over $J$ copies fixes the spin couplings, which can be nonlocal.

| Limit | What converges |
| --- | --- |
| $J\to\infty$ at fixed $M$ | The error of each decoded observable on the evolving state is $O(J^{-1/2})$. Both the bias and the standard deviation vanish, leaving the filtered Hamiltonian flow. |
| $M\to\infty$ | For smooth data the fields, gradients and momenta converge faster than any fixed inverse power of $M$ in each fixed spatial Sobolev norm. |

The initial harmonic condition and the four constraints give zero initial data for the gauge vector and its normal derivative. The Bianchi identity and scalar equation then keep the gauge vector zero. This is why the continuum flow satisfies the Einstein equations. The constraints need not hold exactly at finite $M$ or $J$. [§3 and Appendices A–B](https://math-ai-org.github.io/gravity-research/#spins)

### 4. Recover the metric from matter

Apply opposite scalar pulses to separate preparations of the evolved state. Subtract twice the unperturbed energy from the sum of the two measured energies. With the scalar normalization fixed, momentum pulses measure $A_\ast=N/r$, mixed pulses measure the three shift components, and gradient pulses measure the six entries of $D_\ast=Nrq^{-1}$. In three spatial dimensions,

$$
N=(A_\ast\det D_\ast)^{1/4},\qquad r=N/A_\ast,\qquad q=NrD_\ast^{-1}.
$$

This recovers the lapse $N$, volume density $r$ and spatial metric $q$. The graph state is constructed from the decoded geometry. Comparing its edge weights with the scalar measurement checks the spatial calibration. The same inverse metric appears in the bracket of two normal displacements. [§4](https://math-ai-org.github.io/gravity-research/#readout)

### 5. Test the generator with local clocks

A normal pulse displaces a spatial slice. The quantum Fisher information measures how accurately its duration can be inferred from the state. At fixed resolution, independent copies retain information about any pulse that moves the data. For the separable Hamiltonians of [Appendix J](https://math-ai-org.github.io/gravity-research/#clocks), a preparation concentrating on constrained data can lose this sensitivity in the limit precisely when all normal pulse brackets vanish at those data.

Requiring this at every local analytic constraint solution fixes the quadratic kinetic form, including the relative trace coefficient $-1/2$, under the hypotheses of [Theorem J.3](https://math-ai-org.github.io/gravity-research/gravity.pdf#page=30). Positive scalar energy and positive transverse gravitational energy are separate assumptions.

The ADM constraints and the negative time derivatives of the momenta conjugate to lapse and shift agree on harmonic solutions. Their first variations can differ, so suppressing fluctuations in the constraints alone can leave the clock rates measurable.

For the Hamiltonian of Theorem 1.1, [Theorem J.4](https://math-ai-org.github.io/gravity-research/gravity.pdf#page=32) gives one family of pure initial states that recovers the same classical solution and suppresses both readings. As $J\to\infty$ at fixed $M$ and then $M\to\infty$, the joint Fisher information tends to zero uniformly over the time interval and all pairs of tests in the $H^6$ unit ball. The state is chosen before the observation time and the tests.

## What the result leaves open

**Choice of Hamiltonian.** Appendix H.4 constructs two interactions with the same initial spin state, the same eleven initial canonical pairs and the same displacement bracket. On an expanding solution they predict initial scalar accelerations of $-3H$ and $-3H/2$. The null tests distinguish them. Selecting the interaction from information geometry alone remains open.

**Quantum fluctuations.** The limit is classical. The copy error bound depends on spatial resolution. It does not yet control nonzero gravitational fluctuations as the cutoff is removed. [§5](https://math-ai-org.github.io/gravity-research/#scope)

## Reproduce the results

The [Gowdy comparison](https://math-ai-org.github.io/gravity-research/#results) tests the reduced evolution after the copy limit. At harmonic time 0.13 the maximum absolute errors over all eleven canonical pairs are $4.18\times10^{-5}$, $1.74\times10^{-7}$ and $1.85\times10^{-11}$ for cutoffs 3, 5 and 8 respectively. It uses the exact polarized Gowdy solution with a massless scalar in Appendix E.2.

The [clock calculation](src/python/check_clock_states.py) compares squeezing the ADM constraints alone with squeezing both sets of observables. At cutoff 5, the total clock-rate information falls from $1.62\times10^{-4}$ to $6.61\times10^{-6}$. Run `python src/reproduce.py entanglement --verbose` for the clock checks and the independent lattice calculations. The separate lattice note is outside this release.

Run the [numerical and symbolic checks](src/python/) from the repository root with Python 3.12.

```sh
python3.12 -m venv .venv
. .venv/bin/activate
python -m pip install -r src/requirements.txt
python src/reproduce.py --verbose
```

## Lean formalization

[TorusTheorem.realization](src/lean/Gravity/TorusTheorem.lean) proves all three parts of Theorem 1.1. The proof fixes the spin Hamiltonian before choosing the initial data, derives the [copy bound](src/lean/Gravity/TorusCopyRate.lean) and proves [spatial convergence](src/lean/Gravity/TorusSobolevLimit.lean) of all eleven canonical pairs. It then proves the nonlinear Einstein–scalar equations and verifies the [scalar pulse](src/lean/Gravity/TorusRecovery.lean) and [graph state](src/lean/Gravity/TorusRealizedGraph.lean) measurements.

The proof assumes initial data satisfying the ADM constraints and a smooth evolution of the gauge-fixed action (2.11) with positive lapse and positive definite spatial metric. Lean computes the [second variation](src/lean/Gravity/TorusDensityHessian.lean), proves [stability](src/lean/Gravity/TorusFrozen.lean) and shows that the [harmonic constraints propagate](src/lean/Gravity/TorusPropagation.lean).

The [decoder](src/lean/Gravity/TorusFromData.lean) takes only the coupling, an auxiliary Sobolev order and the initial data. The proof shows that its output agrees with every smooth evolution satisfying those hypotheses. The [flat vacuum example](src/lean/Gravity/TorusVacuum.lean) verifies the hypotheses directly. The [proof guide](src/README.md#theorem-11) maps each part of the theorem to its Lean statements.

### Appendix J in Lean

| Result | What the proof establishes |
| --- | --- |
| Theorem J.1 | Under the displacement law and analyticity assumptions, the [zero-momentum density](src/lean/Gravity/ClockDegreeUniqueness.lean) determines the Hamiltonian. With the order bound, scalar shift symmetry, energy signs, normalization and preserved momentum readings, [Hamiltonian evolution gives the Einstein–scalar equations](src/lean/Gravity/ClockSpacetimeTheorem.lean) with a possible cosmological term. |
| Proposition J.2 | [Local mean readings](src/lean/Gravity/ClockStaticCriterion.lean) recover the constraints under concentration. At fixed cutoff, [independent copies](src/lean/Gravity/ClockStaticCopies.lean) retain positive information for a pulse that moves the data. |
| Theorem J.3 | In the separated class, [weak closure on local analytic solutions](src/lean/Gravity/ClockWaveTheorem.lean) fixes the kinetic form and a common wave coefficient under the theorem’s nondegeneracy hypotheses. [Examples](src/lean/Gravity/ClockShellHessian.lean) show why the energy signs need separate assumptions. |
| Theorem J.4 | The [local criterion](src/lean/Gravity/ClockStaticClass.lean) gives both directions of the single-time equivalence. For the spin Hamiltonian in Theorem 1.1, [the joint limit](src/lean/Gravity/ClockQuantumLimit.lean) proves field convergence and uniform suppression with the same normalized states. |

The proof derives the [unequal-time pairing](src/lean/Gravity/ClockProbePair.lean) by propagating the linearized constraints. For an [isolated initial slice](src/lean/Gravity/ClockInstantIsotropy.lean) it uses the contracted Bianchi identity and the scalar equation at that time. The [source guide](src/README.md#lean-proofs) traces the estimates through the cutoff, covariance and spin-state construction.

With the [pinned Lean toolchain](src/lean/lean-toolchain) and Mathlib revision, run the axiom and [dependency checks](src/lean/ProofPaths.lean), then replay the library with the kernel checker.

```sh
python src/lean/audit.py
(cd src/lean && lake env leanchecker -v Gravity)
```
