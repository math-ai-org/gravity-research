module
public import Gravity.TorusPreparation

/-! For any nonzero coupling the devices are chosen before the
Cauchy data. The field assumption is the smooth Euler–Lagrange
evolution of (2.11) starting from those data. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusCauchyLimit
variable {profile : TorusScheme.Profile} [TorusScheme.Coding profile]
open TorusDynamical TorusModes TorusRecovery TorusCauchy TorusPreparation
open TorusSpacetime (Field)
open TorusParseval (Torus)
open TorusADM (Shift)
open TorusCoefficients (order)
open TorusEmbedding (project)
open Set

def coupling (g : ℝ) := 1 / (2 * g^2)
theorem calibration {g : ℝ} (h : g ≠ 0) : 2 * coupling g * g^2 = 1 := by
  rw [coupling]; field_simp

theorem nonzero {g : ℝ} (h : g ≠ 0) : coupling g ≠ 0 := by
  rw [coupling]; positivity

theorem realization {g : ℝ} (hg : g ≠ 0) (n : ℕ) (h : 6 ≤ 2*n) :
    let B := coupling g
    let A := TorusConcrete.model B h
    let L := device (2*n) A
    (∀ m, SpinDecode.Observables (L m)) ∧
    (∀ m, 0 < m → TorusMeasurement.Logical (L m)) ∧
    ∀ (D : Data), constraints D (g^2) →
    ∀ (X : Field) (I : Set ℝ) (T : Slab)
      (N : ℝ → Torus → ℝ) (β : ℝ → Torus → Shift),
    IsOpen I → T.closed ⊆ I →
    TorusSpacetime.Smooth I X → SplitField I X N β → TorusInitialSlice.Starts D X →
    (∀ t, t ∈ T.closed → TorusFirstVariation.equation B X t) →
    ∃ Z : ∀ m, ℝ → Modes m, (∀ m, Z m 0 = project (2*n) m (initial B h D)) ∧
      CopyLimit B h D L Z T ∧
      Result (2*n) A B (TorusConcrete.atlas h (nonzero hg)) L (lift B h X) Z T ∧
      ∀ t, t ∈ T.closed → TorusEinsteinLimit.Laws (g^2) X t ∧
        Measured (order h) L Z t X (N t) (β t) := by
  obtain ⟨obs,logical,all⟩ := TorusEinsteinLimit.realization n h (calibration hg)
  refine ⟨obs,logical,?_⟩
  intro D c X I T N β hi j u a r eq
  have s := TorusBianchi.region hi u a
  have t : (0 : ℝ) ∈ I := j T.zero
  obtain ⟨Z,res,read⟩ := all X I T N β hi j u a
    (TorusInitialSlice.harmonic r s t) (TorusInitialSlice.constraints r s t a c) eq
  have init (m : ℕ) : Z m 0 = project (2*n) m (initial (coupling g) h D) := by
    rw [start _ _ r s t]
    exact res.initial m
  exact ⟨Z,init,copies init res.copies,res,read⟩

end Gravity.TorusCauchyLimit
