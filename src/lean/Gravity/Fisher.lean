module
public import Gravity.Base

/-! Appendix C.3. The pair criterion uses the sensitivity of the first
pulse. The optimal measurement basis is constructed in the paper. -/
noncomputable section
@[expose] public section
namespace Gravity.Fisher
open Filter Topology

/-- Given the optimal real-basis construction, u is the norm of the
first tangent and y the imaginary component of the second along it. -/
theorem fisherLoss (u y I₁ I₂ I₂₁ phase : ℝ) (first : I₁ = 4*u^2)
    (missed : I₂-I₂₁ = 4*y^2) (mixed : phase = 2*u*y) :
    I₁*(I₂-I₂₁) = 4*phase^2 ∧ (I₁*(I₂-I₂₁) = 0 ↔ phase = 0) := by
  have loss : I₁*(I₂-I₂₁) = 4*phase^2 := by
    rw [first, missed, mixed]
    ring
  exact ⟨loss, by rw [loss]; simp⟩

/-- The criterion survives varying sensitivities and includes zero tangents. -/
theorem weightedLimit {ι : Type} {l : Filter ι} (u y I₁ I₂ I₂₁ phase : ι → ℝ)
    (first : ∀ i, I₁ i = 4*(u i)^2)
    (missed : ∀ i, I₂ i-I₂₁ i = 4*(y i)^2)
    (mixed : ∀ i, phase i = 2*u i*y i) :
    Tendsto (fun i => I₁ i*(I₂ i-I₂₁ i)) l (𝓝 0) ↔ Tendsto phase l (𝓝 0) := by
  have eq : (fun i => I₁ i*(I₂ i-I₂₁ i)) = fun i => 4*(phase i)^2 :=
    funext fun i => (fisherLoss _ _ _ _ _ _ (first i) (missed i) (mixed i)).1
  rw [eq]
  constructor
  · intro h
    apply (tendsto_zero_iff_abs_tendsto_zero phase).mpr
    simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using (h.div_const 4).sqrt
  · intro h
    simpa using (h.pow 2).const_mul (4 : ℝ)

/-- In a real basis take u = t and y = 1/(2t). The absolute loss
vanishes at infinity, while the mixed phase stays one. -/
theorem unweighted :
    Tendsto (fun t : ℝ => 4*(1/(2*t))^2) atTop (𝓝 0) ∧
    ∀ t : ℝ, 0 < t → 2*t*(1/(2*t)) = 1 ∧ 4*t^2*(4*(1/(2*t))^2) = 4 := by
  constructor
  · have h : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    simpa [one_div, mul_inv_rev] using ((h.mul_const (2 : ℝ)⁻¹).pow 2).const_mul (4 : ℝ)
  · intro t ht
    constructor <;> field_simp
    ring

end Gravity.Fisher
