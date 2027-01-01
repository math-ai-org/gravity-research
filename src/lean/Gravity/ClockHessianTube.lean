module
public import Gravity.TorusTaylor

/-! The rapid error of the nonlinear orbit pays any prescribed polynomial
loss when replacing the Hessian at the filtered orbit by the exact one. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockTangent
open TorusModes TorusEmbedding TorusLegendre TorusConsistency
open TorusScheme TorusTail TorusTaylor Filter Set LegendreFlow
open scoped Topology ContDiff
variable (s : ℕ) (C : Coefficients) {U : ℝ → Phase} {T : Slab} {Z : ∀ m, ℝ → Modes m}

theorem insideWidth (rates : TorusOrders.Rapid s U Z T) (r : ℕ) :
    ∀ᶠ m in atTop, ∀ t, t ∈ T.closed → ‖embed s m (Z m t) - U t‖ ≤ width r m := by
  let k := 2 + loss r
  obtain ⟨K,_,e⟩ := rates k (by unfold k; omega)
  have u := TorusGradient.unitPos
  filter_upwards [eventually_gt_atTop 0,e,dominated r k (by unfold k; omega)
    (K * TorusGradient.unit^k)] with m hm h small
  intro t ht
  refine (h t ht).trans (le_trans (le_of_eq ?_) small.le)
  unfold tail
  rw [mul_pow]
  field_simp

theorem close (rates : TorusOrders.Rapid s U Z T) (high : ∀ d, Bounded U T d)
    (cont : ContinuousOn U T.closed) (ok : ∀ t, t ∈ T.closed → U t ∈ region (system s C))
    (r : ℕ) :
    ∀ᶠ m in atTop, ∀ t, t ∈ T.closed →
      cost r m ^ 2 * ‖hessian s C (filtered s m (Z m t)) - hessian s C (U t)‖ ≤ 1 := by
  obtain ⟨a,L,ha,hL,h⟩ := neighbourhood s C (isCompact_Icc.image_of_continuousOn cont)
    (by rintro _ ⟨t,ht,rfl⟩; exact ok t ht)
  obtain ⟨A,hA,reg⟩ := high (1 + loss r)
  have tiny : Tendsto (fun m => width r m * (1+A)) atTop (𝓝 0) := by
    simpa only [zero_mul] using (shrinks r).mul_const (1+A)
  filter_upwards [eventually_gt_atTop 0,absorb r L A,tiny.eventually (gt_mem_nhds ha),
    insideWidth s rates r] with m hm cut δ tube
  intro t ht
  have hp := widthPos r hm
  have h₁ : ‖TorusModes.filter m (U t) - U t‖ ≤ width r m * A := by
    obtain ⟨y,e,hy⟩ := reg t ht
    rw [e]
    exact (cutoff hm _ _).trans (mul_le_mul_of_nonneg_left hy hp.le)
  have h₂ : ‖filtered s m (Z m t) - TorusModes.filter m (U t)‖ ≤ width r m := by
    rw [← dist_eq_norm]
    exact (nonexpansive m _ _).trans (by rw [dist_eq_norm]; exact tube t ht)
  have h₃ : ‖filtered s m (Z m t) - U t‖ ≤ width r m * (1+A) := by
    rw [mul_one_add]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h₂ h₁)
  have q := (h (U t) ⟨t,ht,rfl⟩ _ (Metric.mem_ball.mpr
    (by rw [dist_eq_norm]; exact h₃.trans_lt δ))).2
  exact (mul_le_mul_of_nonneg_left (q.trans (mul_le_mul_of_nonneg_left h₃ hL)) (sq_nonneg _)).trans cut
end Gravity.ClockTangent
