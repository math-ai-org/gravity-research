module
public import Gravity.ClockProbePair

/-! Passing the clock rate to the limit without interchanging a
pointwise limit with differentiation. A uniform bound on the second
derivative gives a uniform estimate for every difference quotient. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockProbe
open Filter Set Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {T : Slab} {C s t : ℝ} {f d a : ℝ → E}

theorem secant (hf : ∀ x ∈ T.closed, HasDerivAt f (d x) x)
    (hd : ∀ x ∈ T.closed, HasDerivAt d (a x) x)
    (b : ∀ x ∈ T.closed, ‖a x‖ ≤ C)
    (ht : t ∈ T.closed) (hs : s ∈ T.closed) (ne : s ≠ t) :
    ‖slope f t s - d t‖ ≤ C * ‖s-t‖ := by
  have c := (norm_nonneg _).trans (b t ht)
  have dist (x : ℝ) (hx : x ∈ uIcc t s) : ‖x-t‖ ≤ ‖s-t‖ := by
    rw [Real.norm_eq_abs,Real.norm_eq_abs]
    rcases mem_uIcc.mp hx with l|l
    · rw [abs_of_nonneg (sub_nonneg.mpr l.1),abs_of_nonneg (sub_nonneg.mpr (le_trans l.1 l.2))]
      exact sub_le_sub_right l.2 _
    rw [abs_of_nonpos (sub_nonpos.mpr l.2),abs_of_nonpos (sub_nonpos.mpr (le_trans l.1 l.2))]
    exact neg_le_neg (sub_le_sub_right l.1 _)
  have bound (x : ℝ) (hx : x ∈ uIcc t s) : ‖d x - d t‖ ≤ C * ‖s-t‖ :=
    ((convex_Icc T.lo T.hi).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r hr => (hd r hr).hasDerivWithinAt) b ht (uIcc_subset_Icc ht hs hx)).trans
      (mul_le_mul_of_nonneg_left (dist x hx) c)
  have h (x : ℝ) (hx : x ∈ uIcc t s) :
      HasDerivWithinAt (fun r => f r - (r-t) • d t) (d x - d t) (uIcc t s) x := by
    simpa only [one_smul] using! ((hf x (uIcc_subset_Icc ht hs hx)).fun_sub
      (((hasDerivAt_id' x).sub_const t).smul_const (d t))).hasDerivWithinAt
  have l := (convex_uIcc t s).norm_image_sub_le_of_norm_hasDerivWithin_le h bound
    left_mem_uIcc right_mem_uIcc
  simp only [sub_self,zero_smul,sub_zero] at l
  rw [← mul_le_mul_iff_right₀ (norm_pos_iff.mpr (sub_ne_zero.mpr ne)),← norm_smul,
    slope_def_module,smul_sub,smul_inv_smul₀ (sub_ne_zero.mpr ne),sub_right_comm]
  exact l.trans_eq (mul_comm _ _)


theorem limitDerivative {F D A : ℕ → ℝ → E}
    (reg : ∀ᶠ m in atTop, ∀ t ∈ T.closed, HasDerivAt (F m) (D m t) t ∧
      HasDerivAt (D m) (A m t) t ∧ ‖A m t‖ ≤ C)
    (converge : ∀ t ∈ T.closed, Tendsto (fun m => F m t) atTop (𝓝 (f t)))
    (velocity : ∀ t ∈ T.closed, Tendsto (fun m => D m t) atTop (𝓝 (d t)))
    (ht : t ∈ T.closed) : HasDerivWithinAt f (d t) T.closed t := by
  rw [hasDerivWithinAt_iff_tendsto_slope,tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (g := fun s => C * ‖s-t‖) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [Set.mem_sdiff,mem_singleton_iff] at hs
    have a : Tendsto (fun m => slope (F m) t s) atTop (𝓝 (slope f t s)) := by
      simp only [slope_def_module]
      exact tendsto_const_nhds.smul ((converge s hs.1).sub (converge t ht))
    apply le_of_tendsto ((a.sub (velocity t ht)).norm)
    filter_upwards [reg] with m hm
    exact secant (fun x hx => (hm x hx).1) (fun x hx => (hm x hx).2.1)
      (fun x hx => (hm x hx).2.2) ht hs.1 hs.2
  have z : ContinuousAt (fun s => C * ‖s-t‖) t := by fun_prop
  simpa using z.continuousWithinAt (s := T.closed \ {t}) |>.tendsto

end Gravity.ClockProbe
