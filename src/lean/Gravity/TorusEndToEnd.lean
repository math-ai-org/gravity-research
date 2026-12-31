module
public import Gravity.TorusADMConstraint
public import Gravity.TorusSobolevLimit

/-! Realization on a finite time slab (Theorem 1.1).
For fixed coupling and Sobolev order the Hamiltonians and the
availability of measurements on any compact regular range precede
the choice of Cauchy data. The continuum hypothesis is smooth
gauge-fixed Euler–Lagrange evolution for (2.11). -/
noncomputable section
@[expose] public section
namespace Gravity.TorusEndToEnd
variable {profile : TorusScheme.Profile} [TorusScheme.Coding profile]
open TorusDynamical TorusModes TorusRecovery TorusCauchy TorusPreparation
open TorusSpacetime (Field)
open TorusParseval (Torus)
open TorusADM (Shift)
open TorusCoefficients (order)
open TorusEmbedding (project)
open TorusCauchyLimit (coupling nonzero calibration)
open TorusRealizedGraph
open Set

theorem initialRead {s : ℕ} {d : 3 ≤ s} {B : ℝ} {U : ℝ → Phase} {D : Data}
    {X : Field} {I : Set ℝ} {N β} (r : TorusInitialSlice.Starts D X)
    (h : TorusBianchi.Region I X) (t : (0:ℝ) ∈ I) (a : SplitField I X N β)
    (p : Physical d B U X N 0) (z : Torus) :
    TorusSiteRead.pi d B (U 0) z =
      GraphSites.pairs (TorusSliceMatter.volume D z • TorusCanonical.P B D z) := by
  have c := a 0 t z
  have m : spacetime X 0 z = metric D z := TorusInitialSlice.metricValue r z
  rw [m] at c
  have l : N 0 z = D.N z := (TorusADM.lapse c (symmetry D z)).symm.trans
    (TorusADM.lapse (split D z) (symmetry D z))
  have e : TorusADMFlux.second (N 0 z) (TorusCoordinateField.Γ X (0,z)) = D.k z := by
    ext i j
    change N 0 z * TorusBianchi.A X i.succ (0,z) 0 j.succ = _
    rw [l,TorusInitialSlice.connection r h t,TorusInduced.extrinsic (TorusSliceDiff.regular r h t)]
  rw [(p z).2,TorusPhysicalMomentum.adm,TorusCanonical.agrees]
  change GraphSites.pairs (TorusADMFlux.momentum B (TorusADM.space (spacetime X 0 z))
    (TorusADMFlux.second (N 0 z) (TorusCoordinateField.Γ X (0,z)))) = _
  rw [e,m]
  rfl

theorem realization {g : ℝ} (hg : g ≠ 0) (n : ℕ) (h : 6 ≤ 2*n) :
    let B := coupling g
    let A := TorusConcrete.model B h
    let L := device (2*n) A
    (∀ m, SpinDecode.Observables (L m)) ∧
    (∀ m, TorusCopyRate.Bound (L m)) ∧
    Setup (order h) B L ∧
    ∀ (D : Data), TorusCanonical.constraints B D →
    ∀ (X : Field) (I : Set ℝ) (T : Slab)
      (N : ℝ → Torus → ℝ) (β : ℝ → Torus → Shift),
    IsOpen I → T.closed ⊆ I →
    TorusSpacetime.Smooth I X → SplitField I X N β → TorusInitialSlice.Starts D X →
    (∀ t, t ∈ T.closed → TorusFirstVariation.equation B X t) →
    let init := fun m => project (2*n) m (initial B h D)
    let U := lift B h X
    ∃ Z : ∀ m, ℝ → Modes m, (∀ m, Z m 0 = init m) ∧
      TorusCopyRate.Prepared L init Z T ∧
      CopyLimit B h D L Z T ∧
      Result (2*n) A B (TorusConcrete.atlas h (nonzero hg)) L U Z T ∧
      TorusSobolevLimit.Uniform L Z U T ∧
      Output (order h) B L init U T ∧
      (∀ z, TorusSiteRead.pi (order h) B (U 0) z =
        GraphSites.pairs (TorusSliceMatter.volume D z • TorusCanonical.P B D z)) ∧
      ∀ t, t ∈ T.closed → TorusEinsteinLimit.Laws (g^2) X t ∧
        Measured (order h) L Z t X (N t) (β t) ∧ Physical (order h) B U X N t := by
  obtain ⟨obs,logical,realize⟩ := TorusCauchyLimit.realization hg n h
  have setup : Setup (order h) (coupling g)
      (device (2*n) (TorusConcrete.model (coupling g) h)) :=
    fun _ k d => TorusInstrument.plan _ _ logical k d
  have rate := fun m => TorusCopyRate.bound (device (2*n) (TorusConcrete.model (coupling g) h) m)
  refine ⟨obs,rate,setup,?_⟩
  intro D adm X I T N β hi j u a r eq
  have s := TorusBianchi.region hi u a
  have t : (0:ℝ) ∈ I := j T.zero
  have c := (TorusADMConstraint.equivalence (calibration hg) r s t).mp adm
  obtain ⟨Z,init,copy,dyn,laws⟩ := realize D c X I T N β hi j u a r eq
  have read := physical h (calibration hg) hi j u a (TorusInitialSlice.harmonic r s t)
    (TorusInitialSlice.constraints r s t a c) eq
  have grid := useSetup setup init dyn.finite dyn.spectral
    ((TorusRealizedGraph.continuous h u a _).mono j)
    (fun _ ht => TorusRealizedGraph.regular h u a _ _ (j ht))
  exact ⟨Z,init,TorusCopyRate.prepared rate init dyn.finite,copy,dyn,
    TorusSobolevLimit.uniform dyn.allOrders,grid,initialRead r s t a (read 0 T.zero),
    fun y hy => ⟨(laws y hy).1,(laws y hy).2,read y hy⟩⟩

end Gravity.TorusEndToEnd
