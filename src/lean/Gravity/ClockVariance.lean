module
public import Gravity.ClockPulse

/-! The measured tangent is projected off the state. Subtracting the
symbol value alone would not in general compute the variance. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockSymbol
open SpinFourier SpinWave SpinLimit ClockDuhamel MeasureTheory Complex
open scoped Real FourierTransform

variable {ι E : Type} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open scoped ComplexInnerProductSpace

def horizontal (v : E) : Op E := 1 - (innerSL ℂ v).smulRight v

omit [CompleteSpace E] in
theorem horizontalApply (v w : E) : horizontal v w = w - ⟪v,w⟫ • v := rfl

omit [CompleteSpace E] in
theorem horizontalSelf {v : E} (hv : ‖v‖ = 1) : horizontal v v = 0 := by
  rw [horizontalApply, inner_self_eq_norm_sq_to_K, hv]
  simp

omit [CompleteSpace E] in
theorem horizontalBound {v : E} (hv : ‖v‖ = 1) (w : E) :
    ‖horizontal v w‖ ≤ ‖w‖ := by
  have h : ⟪⟪v,w⟫ • v, horizontal v w⟫ = 0 := by
    rw [inner_smul_left, horizontalApply, inner_sub_right, inner_smul_right,
      inner_self_eq_norm_sq_to_K, hv]
    simp
  have e := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h
  rw [show ⟪v,w⟫ • v + horizontal v w = w by rw [horizontalApply]; abel] at e
  simp only [← pow_two] at e
  exact le_of_sq_le_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans_eq e.symm) (norm_nonneg _)

def strength (A : Op E) (v : E) (J : ℝ) := ‖horizontal v (A v)‖ / Real.sqrt J

theorem moveState {D : Op E} (hd : star D = -D) (A : Op E) (v : E) (t J : ℝ) :
    strength A (flow D t v) J = strength (star (flow D t) * A * flow D t) v J := by
  have h (w : E) : ⟪v, star (flow D t) w⟫ = ⟪flow D t v, w⟫ := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  unfold strength
  rw [horizontalApply, horizontalApply]
  change _ = ‖star (flow D t) (A (flow D t v)) - ⟪v, star (flow D t) (A (flow D t v))⟫ • v‖ / _
  rw [h, adjointFlow hd]
  conv_lhs => rw [← isometry hd (-t)]
  rw [map_sub, map_smul, SpinDynamics.cancel]

omit [CompleteSpace E] in
theorem compareStrength {A : Op E} {v : E} (hv : ‖v‖ = 1) (r : ℂ) (u : E)
    {J R : ℝ} (hj : 0 < J)
    (e : ‖A v - J • r • v - J • u‖ ≤ R) :
    |strength A v J - Real.sqrt J * ‖horizontal v u‖| ≤ R / Real.sqrt J := by
  have h := (horizontalBound hv _).trans e
  have realMap (w : E) : horizontal v (J • w) = J • horizontal v w :=
    map_smul ((horizontal v).restrictScalars ℝ) _ _
  rw [map_sub, map_sub, realMap, realMap, map_smul, horizontalSelf hv, smul_zero, smul_zero,
    sub_zero] at h
  have k := (abs_norm_sub_norm_le _ _).trans h
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hj] at k
  have hs : 0 < Real.sqrt J := by positivity
  have id : Real.sqrt J * ‖horizontal v u‖ = J * ‖horizontal v u‖ / Real.sqrt J := by
    rw [eq_div_iff hs.ne', mul_right_comm, Real.mul_self_sqrt hj.le]
  rw [strength, id, ← sub_div, abs_div, abs_of_pos hs]
  exact div_le_div_of_nonneg_right k hs.le

end Gravity.ClockSymbol
