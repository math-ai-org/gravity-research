module
public import Gravity.TorusGradient

/-! Spectral truncation in the Sobolev norm, with the physical periods.
The higher derivative norm is measured on the same pair of sequences. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusTail
open TorusModes TorusEmbedding TorusGradient Filter
open scoped Topology

def smoother (r : ℕ) := liftOp (lower r)

def tail (r m : ℕ) := ((unit*(m:ℝ))^r)⁻¹

theorem small {r : ℕ} (hr : 0 < r) : Tendsto (tail r) atTop (𝓝 0) := by
  have big : Tendsto (fun m : ℕ => unit*(m:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop unitPos
  unfold tail
  simpa only [Pi.inv_apply,← inv_pow,zero_pow hr.ne'] using big.inv_tendsto_atTop.pow r

theorem multiplierTail {m : ℕ} (hm : 0 < m) (r : ℕ) {a : Label → ℝ}
    (ha : ∀ j, |a j| ≤ 1) (pos : ∀ j, 0 ≤ a j)
    (flat : ∀ j, ‖wave j‖ ≤ (m:ℝ) → a j = 1) (x : H) :
    ‖multiplier a ha (lower r x) - lower r x‖ ≤ tail r m * ‖x‖ := by
  have hu := unitPos
  have hp : 0 < tail r m := by unfold tail; positivity
  rw [← Real.norm_of_nonneg hp.le,← norm_smul]
  refine lp.norm_mono (by norm_num) (fun j => ?_)
  change ‖a j * ((factor r j)⁻¹ * x j) - (factor r j)⁻¹ * x j‖ ≤ ‖tail r m * x j‖
  by_cases h : ‖wave j‖ ≤ (m:ℝ)
  · rw [flat j h,one_mul,sub_self,norm_zero]; exact norm_nonneg _
  have cmp : unit*(m:ℝ) ≤ weight j := by
    have e := factorBound j
    rw [factor,pow_one] at e
    exact (mul_le_mul_of_nonneg_left (le_of_not_ge h) hu.le).trans e
  have inv : (factor r j)⁻¹ ≤ tail r m := inv_anti₀ (by positivity : 0 < (unit*(m:ℝ))^r)
    (pow_le_pow_left₀ (by positivity) cmp r)
  have non : 0 ≤ (factor r j)⁻¹ := (inv_pos.mpr (TorusModes.pos _ _)).le
  rw [← sub_one_mul,← mul_assoc,norm_mul,norm_mul (tail r m),Real.norm_of_nonneg hp.le]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg non,abs_of_nonpos
    (sub_nonpos.mpr ((le_abs_self _).trans (ha j)))]
  exact (mul_le_of_le_one_left non (by linarith [pos j])).trans inv

theorem phaseTail {m : ℕ} (hm : 0 < m) (r : ℕ) {a : Label → ℝ}
    (ha : ∀ j, |a j| ≤ 1) (pos : ∀ j, 0 ≤ a j)
    (flat : ∀ j, ‖wave j‖ ≤ (m:ℝ) → a j = 1) (x : Phase) :
    ‖liftOp (multiplier a ha) (smoother r x) - smoother r x‖ ≤ tail r m * ‖x‖ := by
  have hu := unitPos
  have hp : 0 < tail r m := by unfold tail; positivity
  apply le_of_sq_le_sq _ (by positivity)
  rw [WithLp.prod_norm_sq_eq_of_L2,mul_pow,WithLp.prod_norm_sq_eq_of_L2,mul_add,
    ← mul_pow,← mul_pow]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (multiplierTail hm r ha pos flat x.fst) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (multiplierTail hm r ha pos flat x.snd) 2)

theorem projection {m : ℕ} (hm : 0 < m) (r : ℕ) (x : Phase) :
    ‖hard m (smoother r x) - smoother r x‖ ≤ tail r m * ‖x‖ := by
  refine phaseTail hm r (maskBound m) (fun _ => by unfold mask; split <;> norm_num) ?_ x
  intro j hj
  have h : j ∈ low m := show ‖wave j‖ < 2*(m:ℝ) by linarith [show 0 < (m:ℝ) by positivity]
  simp [mask,h]

theorem cutoff {m : ℕ} (hm : 0 < m) (r : ℕ) (x : Phase) :
    ‖TorusModes.filter m (smoother r x) - smoother r x‖ ≤ tail r m * ‖x‖ :=
  phaseTail hm r (symbolBound m) (fun j => (TorusModes.range m j).1) (fun _ => pass hm) x

end Gravity.TorusTail
