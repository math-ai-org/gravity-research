module
public import Gravity.TorusEndToEnd
public import Gravity.TorusADMOpen
public import Gravity.TorusPointwise
public import Gravity.TorusDecoded
public import Gravity.TorusSpinCalibrated

/-! Theorem 1.1 with the spin row, polarization frame and local
calibration of Appendix A fixed before the choice of initial data. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusTheorem
open TorusDynamical TorusModes TorusRecovery TorusCauchy TorusPreparation
open TorusSpacetime (Field)
open TorusParseval (Torus)
open TorusADM (Shift)
open TorusCoefficients (order)
open TorusEmbedding (project)
open TorusCauchyLimit (coupling nonzero calibration)
open TorusRealizedGraph
open Set

theorem realization {g : ℝ} (hg : g ≠ 0) (n : ℕ) (h : 6 ≤ 2*n) :
    letI := TorusSpinAxes.setup hg
    (∀ m, TorusSpinCalibrated.Calibration hg m) ∧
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
    TorusPointwise.Smooth I X → SplitField T.closed X N β → TorusInitialSlice.Starts D X →
    (∀ t, t ∈ T.closed → TorusFirstVariation.equation B X t) →
    let init := fun m => project (2*n) m (initial B h D)
    let U := lift B h X
    ∃ Z : ∀ m, ℝ → Modes m, (∀ m, Z m 0 = init m) ∧
      TorusCopyRate.Prepared L init Z T ∧
      CopyLimit B h D L Z T ∧
      Result (2*n) A B (TorusConcrete.atlas h (nonzero hg)) L U Z T ∧
      TorusSobolevLimit.Uniform L Z U T ∧
      TorusDecoded.Output h L init T (g^2) X ∧
      Output (order h) B L init U T ∧
      (∀ z, TorusSiteRead.pi (order h) B (U 0) z =
        GraphSites.pairs (TorusSliceMatter.volume D z • TorusCanonical.P B D z)) ∧
      ∀ t, t ∈ T.closed → TorusEinsteinLimit.Laws (g^2) X t ∧
        Measured (order h) L Z t X (N t) (β t) ∧ Physical (order h) B U X N t := by
  let inst := TorusSpinAxes.setup hg
  obtain ⟨obs,rate,plan,realize⟩ := TorusEndToEnd.realization hg n h
  refine ⟨TorusSpinCalibrated.calibration hg,obs,rate,plan,?_⟩
  intro D adm X I T N β hi j u a r eq
  obtain ⟨J,o,k,v,w⟩ := TorusADMOpen.extend hi j ((TorusPointwise.equivalence I X).mp u) a
  obtain ⟨Z,init,prepared,copy,dyn,uniform,grid,first,laws⟩ :=
    realize D adm X J T _ _ o k v w r eq
  have observed := TorusDecoded.output h _ _ init dyn.joint o v k w (fun t ht => (laws t ht).1)
  refine ⟨Z,init,prepared,copy,dyn,uniform,observed,grid,first,fun t ht => ?_⟩
  obtain ⟨field,measure,read⟩ := laws t ht
  obtain ⟨l,d⟩ := TorusADMOpen.agree a ht
  rw [l,d] at measure
  refine ⟨field,measure,fun z => ?_⟩
  have e := read z
  rw [l] at e
  exact e

end Gravity.TorusTheorem
