module
public import Gravity.TorusPropagation

/-! The dynamical limits, nonlinear Einstein–scalar equations and
metric identification on the same periodic field. At this stage
the initial constraints are given as normal projections. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusEinsteinLimit
variable {profile : TorusScheme.Profile} [TorusScheme.Coding profile]
open TorusDynamical TorusRecovery TorusModes TorusSpacetime
open TorusCoefficients (order)
open TorusParseval (Torus)
open TorusADM Set

def Laws (κ : ℝ) (X : Field) (t : ℝ) :=
  TorusCurrent.wave X t ∧ ∀ z : Torus, TorusEinstein.Einstein κ X (t,z)

theorem realization {B g : ℝ} (n : ℕ) (h : 6 ≤ 2*n) (cal : 2 * B * g^2 = 1) :
    let A := TorusConcrete.model B h
    let D := device (2*n) A
    (∀ m, SpinDecode.Observables (D m)) ∧
    (∀ m, 0 < m → TorusMeasurement.Logical (D m)) ∧
    ∀ (X : Field) (I : Set ℝ) (T : Slab)
      (N : ℝ → Torus → ℝ) (β : ℝ → Torus → Shift),
    IsOpen I → T.closed ⊆ I →
    Smooth I X → SplitField I X N β →
    TorusPropagation.harmonic X → TorusEinstein.constraints (g^2) X (N 0) (β 0) →
    (∀ t, t ∈ T.closed → TorusFirstVariation.equation B X t) →
    ∃ Z : ∀ m, ℝ → Modes m, Result (2*n) A B
      (TorusConcrete.atlas h (show B ≠ 0 by intro b; simp [b] at cal))
      D (lift B h X) Z T ∧
      ∀ t, t ∈ T.closed → Laws (g^2) X t ∧ Measured (order h) D Z t X (N t) (β t) := by
  have nz : B ≠ 0 := by intro b; simp [b] at cal
  obtain ⟨obs,logical,all⟩ := TorusFieldLimit.realization n h nz
  refine ⟨obs,logical,?_⟩
  intro X I T N β hi j u a init constraints eq
  obtain ⟨Z,res,read⟩ := all X I T N β hi j u a eq
  have law := TorusPropagation.einstein cal (TorusBianchi.region hi u a)
    j a (fun t ht => (read t ht).1) init constraints
  exact ⟨Z,res,fun t ht => ⟨⟨(read t ht).1.1,law t ht⟩,(read t ht).2⟩⟩

end Gravity.TorusEinsteinLimit
