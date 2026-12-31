# On Complex Tensor Geometry of Information and Gravity

This package contains the [Lean proof of Theorem 1.1](#theorem-11), supporting results and reproducibility checks for the paper. Run the commands below from this directory. The paper and research archive are independent of the build.

## Numerical And Symbolic Checks

Use Python 3.12 with the pinned versions of NumPy, SciPy and SymPy.

```sh
python3.12 -m venv ../gravity-env
. ../gravity-env/bin/activate
python -m pip install -r requirements.txt
python reproduce.py --verbose
```

The runner isolates each script in a temporary directory. Pass a group name to run just that group.

| Group | Paper | What is checked |
| --- | --- | --- |
| `geometry` | §§2.1, 4.2–4.3 | Graph probabilities and phases, an inhomogeneous spatial metric, kinetic variation and the displacement bracket. |
| `microscopic` | §2.2, Appendices C.3, F, H and I | Singlet calibration, closed transports, register overlaps, Legendre inversion, the Fisher criterion, coherent repetition and extra ray directions. |
| `entanglement` | Appendix J and the lattice note | Lattice modular Hamiltonian, entropy per unit area and its dependence on the cut direction, relative entropy of coherent states, null focusing in three exact metrics, the curvature term induced by dynamical graph weights, the real-time response to expansion, the energies compatible with the displacement law, the energies that allow states without a readable local clock, and a construction of these states. |
| `exchange` | §2.3 and Appendix G | Two boosts of one scalar wave pair and the invariant exchange for six free components of conserved stress. |
| `extension` | §§2.4, 3–4 and Appendices A, C–E | Spin coordinates, scalar probes, graph readout, mean constraints, local variation and nonlinear periodic evolution. |

[The transport check](python/check_transport.py) computes the marked and reference determinants on the 60-dimensional complement of the scalar shifts. It rejects a source that couples to the kernel. On 32 unconstrained samples it recovers the velocity Hessian by polarization, solves for all eleven velocities and computes the energy before comparing with the canonical Hamiltonian. Another 24 samples test the stationary matrices against the metric connection. The unitary dilation is simulated explicitly for three labels. The 60-label check evaluates the determinants directly.

[The pulse check](python/check_fisher.py) constructs a measurement optimal for the first pulse, verifies the sensitivity-weighted identity and tests a common basis for five pulses with dependent tangents. A separate family has absolute loss $t^{-2}$ and phase one. [The scalar wave check](python/check_canonical_exchange.py) keeps the tensor speed free until the first boost fixes it.

[The local variation check](python/check_harmonic_equations.py) compares Euler derivatives with an independent curvature calculation on 96 harmonic jets. [The evolution check](python/check_spin_extension.py) compares eleven canonical pairs with a Gowdy solution of the reduced equations. It also measures a mixed interaction coefficient. [The spectral filter](python/spin_extension.py#L111) and [the integration settings](python/check_spin_extension.py#L204) are specified in Appendix E.2. Run `python reproduce.py extension --verbose` for Appendix E. The Gowdy comparison uses the reduced flow after the copy limit and does not simulate the full spin Hilbert space.

[The composition check](python/check_composition.py) reconstructs a 61-mode Hermitian generator from real inputs and 1,830 pairwise phase comparisons. A two-mode control shows how identical real readings can yield different feedback limits. Small trains are propagated directly and the summed formula is tested on 60 internal modes. These are amplitudes without sampling noise.

The same script integrates the homogeneous scalar alternatives from identical canonical data and checks the eleven harmonic Euler equations. For powers 3, 4 and 9 it computes the Ricci tensor from flat, expanding and negative-curvature metrics. It checks the trace and all metric components, including rejection of the negative root at power 4. The negative-curvature metric is a local patch.

[The probe check](python/check_probes.py) tests loop composition, the six port conditions, coherent repetition, the reachable space of a gate set and the moment criterion for scalar closure. Two encodings of the same scalar profile have different initial two-point fidelities. The periodic example integrates the enlarged matter system and computes the Ricci minor from metric derivatives on grids of 33 and 65 points.

[The entanglement check](python/check_entanglement.py) compares the closed-form lattice modular Hamiltonian with the vacuum correlators and computes the area density of the entropy. It then integrates neighbouring null geodesics in curved metrics and tests the balance with that density. The balance is an assumption in Section 1 of the research note *Vacuum Entropy and Dynamical Lattice Weights*. The script checks its consequences in exact solutions. It also constructs register states whose area entropy is unrelated to the matter flux, so that the balance fails.

[The dynamical weight check](python/check_dynamical_weights.py) evaluates the effective action of Section 2 of the lattice note from graph spectra. It compares the change under a shear and a scalar deformation with the induced curvature term, and tests a stationary point with nonzero matter flux. It also shows that directions which do not generate the grid double the low spectrum and the variation.

[The real-time check](python/check_unitary_response.py) evolves free fields in an expanding metric. It compares their energy with the adiabatic formula of Section 3 of the lattice note and the logarithms of the mode sums with the heat coefficients.

[The path independence check](python/check_path_independence.py) finds all combinations of 53 trial densities for which two normal pulses commute up to the displacement of Appendix J.1. It uses random periodic fields and complex-step derivatives, and compares the null space with the class in Theorem J.1. Modified energies serve as controls.

[The joint invariance check](python/check_joint_invariance.py) drops the prescribed displacement. It solves the momentum constraint for random fields and finds all products of 15 kinetic functions and three potential terms whose pulses commute there, as in Theorem J.3. It also compares product and entangled preparations of up to 1,024 qubits. It runs four processes for about a minute.

[The clock state check](python/check_clock_states.py) differentiates the clock momentum along the harmonic flow independently of the ADM constraints. A flat mode tests the difference between their fluctuations. For Theorem J.4 it builds one Gaussian from both sets of gradients at three times on a Gowdy solution with eleven harmonic pairs. It compares the joint information with (J.11), checks two further times without changing the state and repeats the calculation with ADM-only squeezing. At cutoff 5, joint squeezing reduces the total clock-rate information from $1.62\times10^{-4}$ to $6.61\times10^{-6}$. A separate test evaluates the commutator with the occupation difference on up to 6,400 three-level rows.

The [cell calculation](cell-fluctuations.md) supplements Appendix J. The [numerical and symbolic check](python/check_cell_fluctuations.py) in the `entanglement` group evaluates the row decoder, the curvature gradient and three-dimensional mode sums for two choices of squeezing. It also tests the filtered bracket and compares interactions with matching initial data. [CellFluctuations.lean](lean/Gravity/CellFluctuations.lean) covers the finite shell and covariance bounds and an implication of the two-pulse uncertainty inequality.

## Lean Proofs

Use the version in [lean-toolchain](lean/lean-toolchain) and the pinned Mathlib revision. The cache command is optional.

```sh
cd lean
lake exe cache get $(awk '/^public import Mathlib\./ {print $3}' Gravity/*.lean | sort -u)
python3 audit.py
lake env leanchecker -v Gravity
```

[The audit](lean/audit.py) builds the library and checks the axioms of the named theorems and definitions. It allows only `propext`, `Classical.choice` and `Quot.sound`. [ProofPaths](lean/ProofPaths.lean) checks selected dependencies in proof terms. The final command replays the library with the kernel checker.

| Supporting results | Formal statement and inputs |
| --- | --- |
| Reduced information geometry | [Spectrum](lean/Gravity/Spectrum.lean), [Information](lean/Gravity/Information.lean) and [Readout](lean/Gravity/Readout.lean) give the log-gap law, graph identities and phase pullback under the spectral and chart hypotheses. |
| Transport | [Transport](lean/Gravity/Transport.lean) checks purity given the isotropic spectrum, the affine kernel given its component equations and the marked determinant formula. For a symmetric form, `originExists` and `originLaw` establish existence and the stationary value on the range. `kernelObstruction` excludes sources coupled to a null direction. Frame covariance and the choice of response are inputs. |
| Pulse measurements | [Fisher](lean/Gravity/Fisher.lean) proves the weighted identity and its limit given the optimal tangent decomposition. It checks the fixed-phase counterexample. The construction of the optimal basis and the multi-pulse estimate are written proofs. |
| Local action and feedback | [Composition](lean/Gravity/Composition.lean) checks the port count given equal occupations, polarization, the nine Hessian tests, finite train sum and scalar contact derivatives. Given the real part, `phaseCalibration` recovers the Hermitian matrix from pair comparisons. `hiddenPhase` checks the two-mode example. `vacuumTrace` classifies the roots given the positive scale. The filter argument, weak feedback limit and vacuum field equations are written proofs. |
| Weak gates and extra directions | [Probes](lean/Gravity/Probes.lean) checks the joining limit given the remainder estimates, rank-one cancellation, spectral support at fourth-moment equality and the Ricci minor. `differentRays` proves strict fidelity separation given the latitude populations and angular range. The series estimates, history test, orbit geometry, speed bound and wave map evolution are written proofs. |
| Lattice note | [Equilibrium](lean/Gravity/Equilibrium.lean) proves that null balance fixes the Ricci tensor up to a multiple of the metric, derives the scalar equation from the contracted Bianchi identity when that multiple is constant and checks the second difference of the lattice boost energy. `fixedArea` and `couplingFixed` show that the balance fails for a fixed geometry and for any other coupling. `tracefree` and `multiplier` give the pointwise step from stationarity to the field equations in Theorem 2.1 of the lattice note. The heat expansion and the grid limit are written proofs. `expansionSign` and `noKineticMatch` check the sign arguments of Theorem 3.1 of the lattice note given the energy bound and the adiabatic formula. The balance, modular Hamiltonian, entropy density and Raychaudhuri equation are inputs. |
| Local clocks | `kineticMatch` solves the pointwise coefficient equations of Theorem J.1, `momentumConstraint` gives the constraint from the momentum reading and `volumeEnergy` the sign of the volume term. The reduction of the bracket to these equations and the recursion in the degree of the velocities are written proofs. `clockBound` proves the bound (J.5) on the phase. `divergenceFactor` classifies the gradient response in Theorem J.3 and `jointInvariance` gives its coefficients for quadratic kinetic terms. `clockSlope` and `clockDifferential` derive the rate and its full differential from the clock dependence of the energy. Given equal-time constraint brackets and propagation of the linearized constraints, `jointClockPairing` proves the unequal-time identity for both families. `squeezedPure` checks the purity identity for (J.10). The general kinetic function, the solution of the constraints, the trace-norm limit and the evolution of the spin states are written proofs. |
| Coefficient selection | [CanonicalExchange.ScalarPair](lean/Gravity/CanonicalExchange.lean) derives the common speed and trace coefficient from two boosts and checks the invariant contraction. The canonical class, transverse reduction and invariance of exchange are inputs. |
| Finite spin system | [SpinRows](lean/Gravity/SpinRows.lean) constructs the product preparation and site operators. [SpinFourier](lean/Gravity/SpinFourier.lean) defines the operator integral, proves self-adjointness and identifies the drift by differentiating the same symbol. [SpinExistence](lean/Gravity/SpinExistence.lean) proves existence and uniqueness of the comparison orbit on compact time intervals. |
| Copy limit | [SpinCopy.estimate](lean/Gravity/SpinCopy.lean) gives the state error bound proportional to $(nJ)^{-1/2}$ at fixed resolution. [SpinStandard.realization](lean/Gravity/SpinStandard.lean) constructs the undeformed chart, Hermitian basis and common symbol for a given smooth finite Hamiltonian on a compact regular set. [SpinRealization.fixed](lean/Gravity/SpinRealization.lean) also accepts a supplied symplectic deformation. |
| Spatial limit | [SpatialEnergy](lean/Gravity/SpatialEnergy.lean) derives the commutator, gradient and energy bounds from a kernel representation, moments, integration by parts and coefficient estimates. [SpinContinuum.iterated](lean/Gravity/SpinContinuum.lean) combines this estimate with the copy limit for each continuous linear test. |
| Velocity Hessian | [HarmonicSymbol](lean/Gravity/HarmonicSymbol.lean) evaluates the quadratic density of §2.4 on rank-one derivatives in a Lorentz orthonormal frame. It proves the inverse formula for a timelike covector, positive volume and nonzero coupling. |
| Action principle | [HamiltonLimit](lean/Gravity/HamiltonLimit.lean) passes Hamilton’s equation to a differentiable limit using strong convergence of the filters and dense test directions. [LegendreFlow](lean/Gravity/LegendreFlow.lean) derives stationarity for variations that vanish at both temporal endpoints. |
| Local equations | [NormalVariation](lean/Gravity/NormalVariation.lean) differentiates the determinant and curvature in a normal frame. [ClockVariation](lean/Gravity/ClockVariation.lean) treats the first variation of the harmonic gauge term. [LocalVariation](lean/Gravity/LocalVariation.lean) derives the scalar stress and reduced equations using [time windows](lean/Gravity/TimeTest.lean) and spatial test functions. |
| Harmonic constraints | [HarmonicJets](lean/Gravity/HarmonicJets.lean) checks the contracted Bianchi identity, scalar stress divergence and constraint wave equation. [HarmonicFlow](lean/Gravity/HarmonicFlow.lean) proves uniqueness for a first-order system. [GaugeVariation](lean/Gravity/GaugeVariation.lean) differentiates the reduced equations along frame curves and extends the field equations to both endpoints. |
| Scalar measurements | [SpinPulse](lean/Gravity/SpinPulse.lean) evolves the output state through a displacement. [PulseLimit](lean/Gravity/PulseLimit.lean) passes its energy to the two limits at fixed nonzero pulse size. [ScalarReadout](lean/Gravity/ScalarReadout.lean) and [ScalarResponse](lean/Gravity/ScalarResponse.lean) prove uniqueness of the lapse, shift and spatial metric given the minimally coupled energy and admissible tests. |

### Theorem 1.1

[TorusTheorem.realization](lean/Gravity/TorusTheorem.lean) fixes a spin Hamiltonian at each resolution before the choice of initial data. It treats eleven canonical pairs on the period-48 three-torus, with nonzero coupling $g$, $B=1/(2g^2)$ and an auxiliary even Sobolev index $s\ge 6$.

The initial data obey the [ADM constraints (2.9)](lean/Gravity/TorusCanonical.lean). As in the paper, the proof assumes a smooth evolution of the [Euler–Lagrange equations](lean/Gravity/TorusFirstVariation.lean) for the chosen gauge-fixed density (2.11). The equations, positive lapse and positive spatial metric are required on a compact interval containing zero. [Smoothness](lean/Gravity/TorusPointwise.lean) means smoothness in local spacetime coordinates on an open neighbourhood. [TorusADMOpen](lean/Gravity/TorusADMOpen.lean) extends the regular chart there after shrinking the neighbourhood.

| Theorem 1.1 | Conclusion | Proof |
| --- | --- | --- |
| 1 | Product preparation from the initial slice, self-adjoint generator (3.5) and uniform state error $O(J^{-1/2})$ in (3.6) at each sufficiently high fixed resolution | [Calibration](lean/Gravity/TorusSpinCalibrated.lean), [preparation](lean/Gravity/TorusPreparation.lean), [copy bound](lean/Gravity/TorusCopyRate.lean) |
| 2 | Uniform convergence of fields, spatial gradients and momenta in each fixed Sobolev norm, followed by the nonlinear Einstein–scalar equations (1.1) | [Finite flows](lean/Gravity/TorusDynamical.lean), [Sobolev limits](lean/Gravity/TorusSobolevLimit.lean), [field equations](lean/Gravity/TorusEinsteinLimit.lean), [decoded field](lean/Gravity/TorusDecoded.lean) |
| 3 | Scalar pulse energies determine the spacetime metric. The logarithm of the reduced state gives the inverse spatial metric through a double commutator. Relative phases give the canonical momentum. | [Pulse identification](lean/Gravity/TorusRecovery.lean), [logical measurement](lean/Gravity/TorusRealizedGraph.lean), [grid limit](lean/Gravity/TorusObservation.lean), [ADM momentum](lean/Gravity/TorusPhysicalMomentum.lean) |

#### What the decoder uses

[TorusFromData.decoded](lean/Gravity/TorusFromData.lean) uses only the coupling, the auxiliary Sobolev order and the Cauchy data. It takes the limit of decoded spin expectations along a single copy schedule. The theorem `readout` assumes that a smooth gauge-fixed evolution exists and proves that every such evolution agrees with this field. On any interval of positive length the [equations for the decoded field](lean/Gravity/TorusRestricted.lean) use one-sided derivatives at the endpoints. A single time slice determines field values alone.

[TorusVacuum.realization](lean/Gravity/TorusVacuum.lean) verifies all the hypotheses directly for the flat metric and zero scalar on any such interval. The general theorem leaves smooth existence to the continuum problem. It also takes the choice of action and the scalar normalization as physical inputs.

#### Construction and stability

[The spin chart](lean/Gravity/SpinAtlas.lean) implements the scalar and two transverse traceless channels in a [common polarization frame](lean/Gravity/TorusSpinAxes.lean). For the compact extension in Appendix A, Lean [conjugates a local exchange](lean/Gravity/SpinCompact.lean) on two orthogonal copies of the row space. This gives the prescribed local columns and a symplectic map supported within radius $3/4$. [SpinSymbol](lean/Gravity/SpinSymbol.lean) extends the Hamiltonian and observables on a compact regular range.

[The initial velocities](lean/Gravity/TorusCauchy.lean) include the four entries fixed by the [harmonic condition](lean/Gravity/TorusGaugeData.lean). [Gauss and Codazzi](lean/Gravity/TorusGauss.lean) give the [equivalence](lean/Gravity/TorusADMConstraint.lean) of the four intrinsic constraints and the normal projections of the field equations. The preparation uses the unique inverse Fourier coefficients of the initial positions and velocities.

[HarmonicDensity](lean/Gravity/HarmonicDensity.lean) solves for the eleven velocities. [TorusConcrete](lean/Gravity/TorusConcrete.lean) builds the Hamiltonian from the local frame and the density. [TorusDensityHessian](lean/Gravity/TorusDensityHessian.lean) differentiates the density twice, including the field dependence of the frame. [TorusPhysical](lean/Gravity/TorusPhysical.lean) derives the principal matrices, symmetrizer and energy bounds. [TorusFrozen](lean/Gravity/TorusFrozen.lean) combines this linearization along the smooth solution with the [nonlinear remainder](lean/Gravity/TorusTaylor.lean) and [continuation](lean/Gravity/Continuation.lean) to construct finite trajectories. [TorusOrders](lean/Gravity/TorusOrders.lean) proves convergence of those same trajectories at every fixed order.

#### Variation and measurement

[TorusWeakForm](lean/Gravity/TorusWeakForm.lean) derives the Fourier equations from the local variation. [TorusCurrent](lean/Gravity/TorusCurrent.lean) and [TorusReduced](lean/Gravity/TorusReduced.lean) derive the scalar wave equation and the metric equation with its gauge term. The [contracted Bianchi identity](lean/Gravity/TorusBianchi.lean) and stress conservation give a [homogeneous wave equation](lean/Gravity/TorusConstraintWave.lean) for the harmonic constraint. [TorusPropagation](lean/Gravity/TorusPropagation.lean) proves vanishing initial data and applies [energy uniqueness](lean/Gravity/TorusUniqueness.lean) to remove the gauge term.

[Scalar displacements](lean/Gravity/TorusPulse.lean) have fixed nonzero size during the two limits and leave the metric pairs fixed. [Polarization and torus characters](lean/Gravity/TorusIdentification.lean) recover the metric pointwise. For the second measurement, [TorusInstrument](lean/Gravity/TorusInstrument.lean) fixes the settings on a compact regular range. [GraphApparatus](lean/Gravity/GraphApparatus.lean) implements the unitary and partial trace on the spins. The [matrix logarithm](lean/Gravity/GraphLog.lean) is local near the rescaled heat state. The [phase pullback](lean/Gravity/GraphOneForm.lean) gives the canonical one-form. [GraphLimit](lean/Gravity/GraphLimit.lean) refines the observation grid after the copy and spatial limits.

#### Proof checks

[ProofPaths](lean/ProofPaths.lean) checks selected proof dependencies, inspects the inputs for field equations and stability estimates, and checks that the decoder uses the prepared modes without consulting a reference solution. These are syntactic checks. The distinction between the assumed gauge-fixed evolution and the derived equations can be inspected directly in [TorusFromData](lean/Gravity/TorusFromData.lean).

The supporting results above have their own hypotheses. In particular, the abstract variation lemmas and the additional measurements in Appendices H and I are separate from the proof of Theorem 1.1.
