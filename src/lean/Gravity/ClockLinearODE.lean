module
public import Gravity.ClockHamilton

/-! A linear time-dependent equation on a compact slab. Picard iteration
uses a time step independent of the initial norm, in either time direction. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockLinearODE
open Set Metric Filter Topology
open scoped NNReal
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def augmented (A : ℝ → E →L[ℝ] E) (x : ℝ × E) := ((1 : ℝ),A x.1 x.2)

theorem localStep (A : ℝ → E →L[ℝ] E) (reg : Continuous A) {K : ℝ≥0}
    (bound : ∀ t, ‖A t‖ ≤ K) {d : ℝ} (hd : 0 < d) (small : 4*(K : ℝ)*d ≤ 1)
    (x : ℝ × E) : SpinExistence.ExistsOn (augmented A) x d := by
  let a : Icc (-2*d) (2*d) := ⟨0,by constructor <;> linarith⟩
  have h : IsPicardLindelof (fun t v => A (x.1+t) v) a 0
      (2*‖x.2‖₊) ‖x.2‖₊ (K*(2*‖x.2‖₊)) K := by
    constructor
    · exact fun t _ => ((A _).lipschitzWith.weaken (show ‖A (x.1+t)‖₊ ≤ K from bound _)).lipschitzOnWith
    · intro v _
      exact ((reg.comp (continuous_const.add continuous_id)).clm_apply continuous_const).continuousOn
    · intro t _ v hv
      have e := mem_closedBall.mp hv
      rw [dist_zero_right] at e
      simpa using ((A (x.1+t)).le_of_opNorm_le (bound _) v).trans
        (mul_le_mul_of_nonneg_left e K.coe_nonneg)
    · simp only [a,NNReal.coe_mul,NNReal.coe_ofNat,sub_zero,zero_sub,neg_mul,neg_neg,max_self]
      nlinarith [mul_le_mul_of_nonneg_right small (NNReal.coe_nonneg ‖x.2‖₊)]
  obtain ⟨q,hq,k⟩ := h.exists_eq_forall_mem_Icc_hasDerivWithinAt
    (x := x.2) (by simp)
  change q 0 = x.2 at hq
  refine ⟨fun t => (x.1+t,q t),by simp [hq],fun t ht => ?_⟩
  have a := abs_le.mp ht
  have b : t ∈ Ioo (-2*d) (2*d) := by constructor <;> linarith [a.1,a.2]
  exact ((hasDerivAt_id' t).const_add x.1).prodMk
    ((k t (Ioo_subset_Icc_self b)).hasDerivAt (Icc_mem_nhds b.1 b.2))

theorem globalStep (A : ℝ → E →L[ℝ] E) (reg : Continuous A) {K : ℝ≥0}
    (bound : ∀ t, ‖A t‖ ≤ K) (x : E) (T : Slab) :
    ∃ y : ℝ → E, y 0 = x ∧ ∀ t ∈ T.closed, HasDerivAt y (A t (y t)) t := by
  let d := (4*(K:ℝ)+1)⁻¹
  have hd : 0 < d := by unfold d; positivity
  have small : 4*(K:ℝ)*d ≤ 1 := by
    unfold d
    rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    linarith
  have step := localStep A reg bound hd small
  have iter (k : ℕ) : SpinExistence.ExistsOn (augmented A) (0,x) (k*d) := by
    induction k with
    | zero =>
      obtain ⟨q,init,eq⟩ := step (0,x)
      exact ⟨q,init,fun t ht => eq t (ht.trans (by simpa using hd.le))⟩
    | succ k ih =>
      obtain ⟨q,init,eq⟩ := ih
      rw [Nat.cast_succ,add_mul,one_mul]
      exact SpinExistence.extend (good := fun _ => True) hd (by positivity)
        (fun v _ => step v) q init eq (fun _ _ => trivial)
  obtain ⟨k,hk⟩ := exists_nat_gt (T.radius/d)
  obtain ⟨q,init,eq⟩ := iter k
  have w (t : ℝ) (ht : t ∈ T.closed) := eq t ((Slab.bound ht).trans ((div_lt_iff₀ hd).mp hk).le)
  have fst (t : ℝ) (ht : t ∈ T.closed) : HasDerivAt (fun r => (q r).1) 1 t :=
    (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.comp_hasDerivAt _ (w t ht)
  refine ⟨fun t => (q t).2,by simp [init],fun t ht => ?_⟩
  have id : (q t).1 - t = 0 :=
    ClockTime.propagate (fun r => (q r).1-r) 0
      (fun r hr => by simpa using! (fst r hr).fun_sub (hasDerivAt_id' r))
      (C := 0) (fun _ _ => by simp) T.zero ht (by simp [init])
  have snd : HasDerivAt (fun r => (q r).2) (A (q t).1 (q t).2) t :=
    (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt.comp_hasDerivAt _ (w t ht)
  rwa [sub_eq_zero.mp id] at snd

theorem solve {T : Slab} (A : ℝ → E →L[ℝ] E) (reg : ContinuousOn A T.closed) (x : E) :
    ∃ y : ℝ → E, y 0 = x ∧ ∀ t ∈ T.closed, HasDerivAt y (A t (y t)) t := by
  let u := fun t => max T.lo (min T.hi t)
  have h (t : ℝ) : u t ∈ T.closed :=
    ⟨le_max_left _ _,max_le T.ordered (min_le_left _ _)⟩
  obtain ⟨K,k⟩ := isCompact_Icc.exists_bound_of_continuousOn reg
  obtain ⟨y,b,e⟩ := globalStep (A ∘ u) (reg.comp_continuous (by unfold u; fun_prop) h)
    (K := ⟨K,(norm_nonneg _).trans (k 0 T.zero)⟩) (fun t => k _ (h t)) x T
  exact ⟨y,b,fun t ht => by simpa [u,min_eq_right ht.2,max_eq_right ht.1] using e t ht⟩

end Gravity.ClockLinearODE
