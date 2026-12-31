module
public import Gravity.TorusReduced

/-! The gauge-fixed metric equation, scalar wave equation and pulse
readout refer to the field obtained in both spin limits. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusFieldLimit
variable {profile : TorusScheme.Profile} [TorusScheme.Coding profile]
open TorusDynamical TorusRecovery TorusModes TorusSpacetime TorusCoordinateField
open TorusCoefficients (order)
open TorusParseval (Torus)
open TorusADM Set

def Equations (B : ℝ) (X : Field) (t : ℝ) :=
  TorusCurrent.wave X t ∧ ∀ z, TorusReduced.equation B X (t,z)

theorem derive {I : Set ℝ} {X : Field} {B t : ℝ} {N : ℝ → Torus → ℝ}
    {β : ℝ → Torus → Shift} (hi : IsOpen I) (h : Smooth I X) (a : SplitField I X N β)
    (ht : t ∈ I) (eq : TorusFirstVariation.equation B X t) : Equations B X t :=
  ⟨TorusCurrent.equation B hi a ht eq,fun z => TorusReduced.reduced B hi h
    (p := (t,z)) ht (TorusADM.chart (a t ht z)) eq⟩

theorem realization {B : ℝ} (n : ℕ) (h : 6 ≤ 2*n) (nz : B ≠ 0) :
    let A := TorusConcrete.model B h
    let D := device (2*n) A
    (∀ m, SpinDecode.Observables (D m)) ∧
    (∀ m, 0 < m → TorusMeasurement.Logical (D m)) ∧
    ∀ (X : Field) (I : Set ℝ) (T : Slab)
      (N : ℝ → Torus → ℝ) (β : ℝ → Torus → Shift),
    IsOpen I → T.closed ⊆ I →
    Smooth I X → SplitField I X N β →
    (∀ t, t ∈ T.closed → TorusFirstVariation.equation B X t) →
    ∃ Z : ∀ m, ℝ → Modes m, Result (2*n) A B (TorusConcrete.atlas h nz)
      D (lift B h X) Z T ∧
      ∀ t, t ∈ T.closed → Equations B X t ∧ Measured (order h) D Z t X (N t) (β t) := by
  obtain ⟨obs,logical,rec⟩ := TorusRecovery.realization n h nz
  refine ⟨obs,logical,?_⟩
  intro X I T N β hi j u a eq
  obtain ⟨Z,res,read⟩ := rec X I T N β hi j u a eq
  exact ⟨Z,res,fun t ht => ⟨derive hi u a (j ht) (eq t ht),read t ht⟩⟩

end Gravity.TorusFieldLimit
