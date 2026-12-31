# On Complex Tensor Geometry of Information and Gravity

This package contains the Lean proofs and reproducibility checks for the finite spin Hamiltonian and the alternative measurements in Appendices H and I. Run the commands below from this directory. The paper and research archive are independent of the build.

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
| `exchange` | §2.3 and Appendix G | Two boosts of one scalar wave pair and the invariant exchange for six free components of conserved stress. |
| `extension` | §§2.4, 3–4 and Appendices A, C–E | Spin coordinates, scalar probes, graph readout, mean constraints, local variation and nonlinear periodic evolution. |

[The transport check](python/check_transport.py) computes the marked and reference determinants on the 60-dimensional complement of the scalar shifts. It rejects a source that couples to the kernel. On 32 unconstrained samples it recovers the velocity Hessian by polarization, solves for all eleven velocities and computes the energy before comparing with the canonical Hamiltonian. Another 24 samples test the stationary matrices against the metric connection. The unitary dilation is simulated explicitly for three labels. The 60-label check evaluates the determinants directly.

[The pulse check](python/check_fisher.py) constructs a measurement optimal for the first pulse, verifies the sensitivity-weighted identity and tests a common basis for five pulses with dependent tangents. A separate family has absolute loss $t^{-2}$ and phase one. [The scalar wave check](python/check_canonical_exchange.py) keeps the tensor speed free until the first boost fixes it.

[The local variation check](python/check_harmonic_equations.py) compares Euler derivatives with an independent curvature calculation on 96 harmonic jets. [The evolution check](python/check_spin_extension.py) compares eleven canonical pairs with a Gowdy solution of the reduced equations. It also measures a mixed interaction coefficient. [The spectral filter](python/spin_extension.py#L111) and [the integration settings](python/check_spin_extension.py#L204) are specified in Appendix E.2. Run `python reproduce.py extension --verbose` for Appendix E. The Gowdy comparison uses the reduced flow after the copy limit and does not simulate the full spin Hilbert space.

[The composition check](python/check_composition.py) reconstructs a 61-mode Hermitian generator from real inputs and 1,830 pairwise phase comparisons. A two-mode control shows how identical real readings can yield different feedback limits. Small trains are propagated directly and the summed formula is tested on 60 internal modes. These are amplitudes without sampling noise.

The same script integrates the homogeneous scalar alternatives from identical canonical data and checks the eleven harmonic Euler equations. For powers 3, 4 and 9 it computes the Ricci tensor from flat, expanding and negative-curvature metrics. It checks the trace and all metric components, including rejection of the negative root at power 4. The negative-curvature metric is a local patch.

[The probe check](python/check_probes.py) tests loop composition, the six port conditions, coherent repetition, the reachable space of a gate set and the moment criterion for scalar closure. Two encodings of the same scalar profile have different initial two-point fidelities. The periodic example integrates the enlarged matter system and computes the Ricci minor from metric derivatives on grids of 33 and 65 points.

## Lean Proofs

Use the version in [lean-toolchain](lean/lean-toolchain) and the pinned Mathlib revision. The cache command is optional.

```sh
cd lean
lake exe cache get $(awk '/^public import Mathlib\./ {print $3}' Gravity/*.lean | sort -u)
python3 audit.py
lake env leanchecker -v Gravity
```

[The audit](lean/audit.py) builds the library and checks the axioms of the named theorems and definitions. It allows only `propext`, `Classical.choice` and `Quot.sound`. [ProofPaths](lean/ProofPaths.lean) checks selected dependencies in proof terms. The final command replays the library with the kernel checker.

| Result | Formal statement and inputs |
| --- | --- |
| Reduced information geometry | [Spectrum](lean/Gravity/Spectrum.lean), [Information](lean/Gravity/Information.lean) and [Readout](lean/Gravity/Readout.lean) give the log-gap law, graph identities and phase pullback under the spectral and chart hypotheses. |
| Transport | [Transport](lean/Gravity/Transport.lean) checks purity given the isotropic spectrum, the affine kernel given its component equations and the marked determinant formula. For a symmetric form, `originExists` and `originLaw` establish existence and the stationary value on the range. `kernelObstruction` excludes sources coupled to a null direction. Frame covariance and the choice of response are inputs. |
| Pulse measurements | [Fisher](lean/Gravity/Fisher.lean) proves the weighted identity and its limit given the optimal tangent decomposition. It checks the fixed-phase counterexample. The construction of the optimal basis and the multi-pulse estimate are written proofs. |
| Local action and feedback | [Composition](lean/Gravity/Composition.lean) checks the port count given equal occupations, polarization, the nine Hessian tests, finite train sum and scalar contact derivatives. Given the real part, `phaseCalibration` recovers the Hermitian matrix from pair comparisons. `hiddenPhase` checks the two-mode example. `vacuumTrace` classifies the roots given the positive scale. The filter argument, weak feedback limit and vacuum field equations are written proofs. |
| Weak gates and extra directions | [Probes](lean/Gravity/Probes.lean) checks the joining limit given the remainder estimates, rank-one cancellation, spectral support at fourth-moment equality and the Ricci minor. `differentRays` proves strict fidelity separation given the latitude populations and angular range. The series estimates, history test, orbit geometry, speed bound and wave map evolution are written proofs. |
| Coefficient selection | [CanonicalExchange.ScalarPair](lean/Gravity/CanonicalExchange.lean) derives the common speed and trace coefficient from two boosts and checks the invariant contraction. The canonical class, transverse reduction and invariance of exchange are inputs. |
| Finite spin system | [SpinRows](lean/Gravity/SpinRows.lean) constructs the product preparation and site operators. [SpinFourier](lean/Gravity/SpinFourier.lean) defines the operator integral, proves self-adjointness and identifies the drift by differentiating the same symbol. [SpinExistence](lean/Gravity/SpinExistence.lean) proves existence and uniqueness of the comparison orbit on compact time intervals. |
| Copy limit | [SpinCopy.estimate](lean/Gravity/SpinCopy.lean) gives the state error bound proportional to $(nJ)^{-1/2}$ at fixed resolution. [SpinStandard.realization](lean/Gravity/SpinStandard.lean) constructs the undeformed chart, Hermitian basis and common symbol for a given smooth finite Hamiltonian on a compact regular set. [SpinRealization.fixed](lean/Gravity/SpinRealization.lean) also accepts a supplied symplectic deformation. |
| Spatial limit | [SpatialEnergy](lean/Gravity/SpatialEnergy.lean) derives the commutator, gradient and energy bounds from a kernel representation, moments, integration by parts and coefficient estimates. [SpinContinuum.iterated](lean/Gravity/SpinContinuum.lean) combines this estimate with the copy limit for each continuous linear test. |
| Velocity Hessian | [HarmonicSymbol](lean/Gravity/HarmonicSymbol.lean) evaluates the quadratic density of §2.4 on rank-one derivatives in a Lorentz orthonormal frame. It proves the inverse formula for a timelike covector, positive volume and nonzero coupling. |
| Action principle | [HamiltonLimit](lean/Gravity/HamiltonLimit.lean) passes Hamilton’s equation to a differentiable limit using strong convergence of the filters and dense test directions. [LegendreFlow](lean/Gravity/LegendreFlow.lean) derives stationarity for variations that vanish at both temporal endpoints. |
| Local equations | [NormalVariation](lean/Gravity/NormalVariation.lean) differentiates the determinant and curvature in a normal frame. [ClockVariation](lean/Gravity/ClockVariation.lean) treats the first variation of the harmonic gauge term. [LocalVariation](lean/Gravity/LocalVariation.lean) derives the scalar stress and reduced equations using [time windows](lean/Gravity/TimeTest.lean) and spatial test functions. |
| Harmonic constraints | [HarmonicJets](lean/Gravity/HarmonicJets.lean) checks the contracted Bianchi identity, scalar stress divergence and constraint wave equation. [HarmonicFlow](lean/Gravity/HarmonicFlow.lean) proves uniqueness for a first-order system. [GaugeVariation](lean/Gravity/GaugeVariation.lean) differentiates the reduced equations along frame curves and extends the field equations to both endpoints. |
| Scalar measurements | [SpinPulse](lean/Gravity/SpinPulse.lean) evolves the output state through a displacement. [PulseLimit](lean/Gravity/PulseLimit.lean) passes its energy to the two limits at fixed nonzero pulse size. [ScalarReadout](lean/Gravity/ScalarReadout.lean) and [ScalarResponse](lean/Gravity/ScalarResponse.lean) prove uniqueness of the lapse, shift and spatial metric given the minimally coupled energy and admissible tests. |

### Scope of the Conditional Theorem

[TorusRealization.realization](lean/Gravity/TorusRealization.lean) specializes [EinsteinLimit.conditional](lean/Gravity/EinsteinLimit.lean) to eleven canonical pairs on the period-48 torus. Fix a base Sobolev index $s$, a regular chart for the density in §2.4 and the geometric variation data. The theorem chooses the spin devices before the initial conditions. Its reference curve satisfies the gauge-fixed Hamilton equations tested against finite Fourier polynomials. The conclusion includes the Einstein–scalar equations for the limiting jets, given the initial constraints and the geometric hypotheses.

* [HarmonicDensity](lean/Gravity/HarmonicDensity.lean) computes the momentum offset for arbitrary background first derivatives and solves for the eleven velocities at a point. [TorusDensity](lean/Gravity/TorusDensity.lean) defines the spatial Hamiltonian directly from these formulas. Its agreement with [the Legendre transform](lean/Gravity/TorusLegendre.lean) requires the coefficient representation and closure under the pointwise inverse. Under those assumptions the spin symbol represents this integral in a neighbourhood of the comparison path on the phase slice.
* [TorusParseval](lean/Gravity/TorusParseval.lean) constructs real fields in normalized coordinates $t=x/48$. [TorusCoordinates](lean/Gravity/TorusCoordinates.lean) and [TorusFrame](lean/Gravity/TorusFrame.lean) implement the Frobenius basis, tetrad and dual momentum map. The Fourier pairing equals the integrated pairing.
* [HarmonicInitial](lean/Gravity/HarmonicInitial.lean) solves for the unique lapse and shift velocities that impose the harmonic condition. The calculation fixes the spatial divergence and the rate of change of the volume density. Identifying the trial gauge vector with the divergence of the densitized inverse metric and specifying the initial constraints remain geometric inputs.
* [TorusModes](lean/Gravity/TorusModes.lean), [TorusEmbedding](lean/Gravity/TorusEmbedding.lean) and [TorusScheme](lean/Gravity/TorusScheme.lean) construct the weighted coefficient spaces, symplectic embedding, Fourier projection, smooth cutoff and compact regular sets. [TorusEquation](lean/Gravity/TorusEquation.lean) derives both filters in the finite equations from the restricted Hamiltonian.
* [TorusGraph](lean/Gravity/TorusGraph.lean) keeps the gradient slots independent when applying the principal matrices. [TorusKernel](lean/Gravity/TorusKernel.lean) derives the translation integrals and commutator estimates by Fourier inversion. [TorusConsistency](lean/Gravity/TorusConsistency.lean) bounds the truncation error on the reference curve. [TorusStability](lean/Gravity/TorusStability.lean) and [Continuation](lean/Gravity/Continuation.lean) use local coefficient estimates to construct the finite paths. [TorusOrders](lean/Gravity/TorusOrders.lean) uses the finite frequency range and the smooth reference to transfer the estimates at $s$ to every fixed Sobolev order. The same paths have errors $O(M^{-r})$ for every positive integer $r$ at each order.
* [SpinMoments](lean/Gravity/SpinMoments.lean) sums the component errors on the evolving state. [SpinJoint](lean/Gravity/SpinJoint.lean) and [TorusDecode](lean/Gravity/TorusDecode.lean) prove the sufficient copy count in §3.4 for the real position and momentum observables. The weighted norm of the mode errors on the state is at most $1/n$ through Sobolev order $n+1$ for $|t|\le n$ within the chart. The same devices and copy threshold give uniform convergence of the expectation values in each fixed Sobolev norm. The pulse experiments still take the two limits in succession.
* [SpinSymmetry](lean/Gravity/SpinSymmetry.lean) proves that the evolved state remains in the symmetric subspace. [SpinLogical](lean/Gravity/SpinLogical.lean) implements the readout on the original spins. [SpinRotation](lean/Gravity/SpinRotation.lean) and [SpinMeasurement](lean/Gravity/SpinMeasurement.lean) bound the error of the quantized rotation. For a smooth target state orthogonal to the reference label on the measurement range, [TorusMeasurement](lean/Gravity/TorusMeasurement.lean) bounds each reduced matrix entry error by $A(T)/\sqrt{nJ}$ at fixed resolution. The unitary is independent of the initial data and the observation time.
* [ScalarAction](lean/Gravity/ScalarAction.lean) derives the central energy difference from a scalar action and a momentum pairing at arbitrary trial velocities. [ScalarExperiment](lean/Gravity/ScalarExperiment.lean) constructs admissible pulse sizes and approximations for a given family of displacement directions. The measurement conclusion requires a compatible scalar sector.

Theorem 1.1 still needs the following identifications and estimates for the specific density in §2.4.

* Construct the tetrad and the three smooth Sobolev coefficient maps required by `TorusDensity.Atlas`. Prove that the pointwise inverse preserves the velocity space. Construct the initial canonical data from the geometric data. The current chart is $T_0$. The sign calibration and compactly supported deformation of Appendix A remain open in Lean.
* [TorusWave](lean/Gravity/TorusWave.lean) and [TorusJacobian](lean/Gravity/TorusJacobian.lean) prove positivity and principal symmetry for the transformed wave system under metric and inverse bounds. Identify that system with the principal part of the density. Verify the operator, time, translation and nonlinear remainder bounds in `TorusStability.Estimates` uniformly at nearby finite states.
* Construct [the local variations](lean/Gravity/LocalVariation.lean) for these fields. [BoundaryFlux](lean/Gravity/BoundaryFlux.lean) proves cancellation from compact spatial currents and temporal endpoint factors. The pointwise divergence identities must hold on every compatible path before imposing momentum evolution. The normal frames, connection derivatives and first-order constraint system still need geometric realizations.
* Construct the scalar lifts and identify the metric in the scalar action with the one used for curvature. For Appendix C, construct the smooth graph state on the compact measurement range, prove continuity of the logarithm on its reduced states and pass to the observation-grid limit.

[ProofPaths](lean/ProofPaths.lean) inspects the dependencies of the proofs and selected input declarations. It checks for direct uses of stationarity, the reduced equations, the full field equations and the assumed Fourier representations in the new inputs. It cannot exclude mathematically equivalent assumptions written another way.

The auxiliary statements [SpinExtension.hamiltonian](lean/Gravity/SpinExtension.lean), [SpinLimit.observable](lean/Gravity/SpinLimit.lean) and [FilteredEnergy.uniform](lean/Gravity/FilteredEnergy.lean) have separate hypotheses. The maximum-norm estimate in [SpinCopy](lean/Gravity/SpinCopy.lean) can have different constants from §3.3. [ScalarProbe](lean/Gravity/ScalarProbe.lean) contains the pointwise reconstruction formulas. [ScalarVariation.component](lean/Gravity/ScalarVariation.lean) assumes the Jacobi and Palatini formulas in a separate ungauged calculation. [Variation](lean/Gravity/Variation.lean) accepts a general stress as input.
