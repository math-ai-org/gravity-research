module
public import Gravity.TorusOrders

/-! The nonlinear error can be estimated on a shrinking neighbourhood
of the smooth reference. Only the Hessian at the unfiltered reference
is needed to identify the principal symbol. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusTaylor
open TorusModes TorusEmbedding TorusGradient TorusLegendre TorusConsistency
open TorusScheme TorusTail TorusStability Filter Set LegendreFlow
open scoped Topology ContDiff

variable (s : ℕ) (C : Coefficients)

def hessian := fderiv ℝ (dH s C)

theorem neighbourhood {K : Set Phase} (compact : IsCompact K) (ok : K ⊆ region (system s C)) :
    ∃ a L : ℝ, 0 < a ∧ 0 ≤ L ∧ ∀ x ∈ K, ∀ z ∈ Metric.ball x a,
      DifferentiableAt ℝ (dH s C) z ∧
      ‖hessian s C z - hessian s C x‖ ≤ L * ‖z-x‖ := by
  have near (x : K) : ∃ V : Set Phase, ∃ L : NNReal,
      IsOpen V ∧ x.val ∈ V ∧ V ⊆ region (system s C) ∧ LipschitzOnWith L (hessian s C) V := by
    have reg : ContDiffAt ℝ ∞ (energy (system s C)) x.val ∧ Regular (system s C) x.val :=
      interior_subset (ok x.prop)
    have grad : ContDiffAt ℝ 2 (dH s C) x.val := reg.1.fderiv_right (by simp)
    have h : ContDiffAt ℝ 1 (hessian s C) x.val := grad.fderiv_right (by norm_num)
    obtain ⟨L,U,hu,lip⟩ := h.exists_lipschitzOnWith
    exact ⟨interior U ∩ region (system s C),L,isOpen_interior.inter isOpen_interior,
      ⟨mem_interior_iff_mem_nhds.mpr hu,ok x.prop⟩,inter_subset_right,
      lip.mono (inter_subset_left.trans interior_subset)⟩
  choose V L op mem inside lip using near
  obtain ⟨A,cover⟩ := compact.elim_finite_subcover V op
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem _⟩)
  have c : K ⊆ ⋃ i : A, V i.val := by
    intro x hx
    obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp (cover hx)
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,h⟩
  obtain ⟨a,ha,small⟩ := lebesgue_number_lemma_of_metric compact (fun i : A => op i.val) c
  refine ⟨a,∑ i ∈ A, (L i : ℝ),ha,Finset.sum_nonneg (fun _ _ => by positivity),?_⟩
  intro x hx z hz
  obtain ⟨i,hi⟩ := small x hx
  have reg : ContDiffAt ℝ ∞ (energy (system s C)) z ∧ Regular (system s C) z :=
    interior_subset (inside i.val (hi hz))
  have grad : ContDiffAt ℝ 1 (dH s C) z := reg.1.fderiv_right (by simp)
  exact ⟨grad.differentiableAt one_ne_zero,
    ((lip i.val).norm_sub_le (hi hz) (hi (Metric.mem_ball_self ha))).trans
      (mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun y => (L y : ℝ))
        (fun _ _ => by positivity) i.property) (norm_nonneg _))⟩

theorem remainder {a L r : ℝ} {x y z : Phase} (small : r < a) (nonneg : 0 ≤ L)
    (bound : ∀ p ∈ Metric.ball x a, DifferentiableAt ℝ (dH s C) p ∧
      ‖hessian s C p - hessian s C x‖ ≤ L * ‖p-x‖)
    (hy : ‖y-x‖ ≤ r) (hz : ‖z-x‖ ≤ r) :
    ‖dH s C z - dH s C y - hessian s C x (z-y)‖ ≤ L*r*‖z-y‖ := by
  have sub := Metric.closedBall_subset_ball (x := x) small
  refine Convex.norm_image_sub_le_of_norm_fderiv_le'
    (fun p hp => (bound p (sub hp)).1) (fun p hp => ?_) (convex_closedBall x r)
    (by rwa [Metric.mem_closedBall,dist_eq_norm]) (by rwa [Metric.mem_closedBall,dist_eq_norm])
  rw [Metric.mem_closedBall,dist_eq_norm] at hp
  exact (bound p (sub (by rwa [Metric.mem_closedBall,dist_eq_norm]))).2.trans
    (mul_le_mul_of_nonneg_left hp nonneg)


def width (s m : ℕ) := TorusTail.tail (1 + loss s) m

theorem widthPos {m : ℕ} (hm : 0 < m) : 0 < width s m := by
  have hu := unitPos
  unfold width TorusTail.tail
  positivity

theorem shrinks : Tendsto (width s) atTop (𝓝 0) := TorusTail.small (by omega)

theorem dominated (r : ℕ) (hr : 1 + loss s < r) (B : ℝ) :
    ∀ᶠ m in atTop, TorusTail.tail r m * B < width s m := by
  obtain ⟨k,pk,e⟩ : ∃ k : ℕ, 0 < k ∧ r = 1 + loss s + k :=
    ⟨r-(1+loss s),by omega,by omega⟩
  have lim : Tendsto (fun m => TorusTail.tail k m * B) atTop (𝓝 0) := by
    simpa using (TorusTail.small pk).mul_const B
  filter_upwards [eventually_gt_atTop 0,lim.eventually (gt_mem_nhds zero_lt_one)] with m hm h
  have eq : TorusTail.tail r m = width s m * TorusTail.tail k m := by
    rw [e,width,TorusTail.tail,TorusTail.tail,TorusTail.tail,pow_add,mul_inv_rev,mul_comm]
  rw [eq,mul_assoc]
  exact mul_lt_of_lt_one_right (widthPos s hm) h

theorem absorb (L A : ℝ) :
    ∀ᶠ m in atTop, TorusConsistency.cost s m ^ 2 * (L * (width s m * (1+A))) ≤ 1 := by
  have lim : Tendsto (fun m => TorusTail.tail 1 m * ((constant/unit)^loss s * L * (1+A)))
      atTop (𝓝 0) := by
    simpa only [zero_mul] using (TorusTail.small zero_lt_one).mul_const
      ((constant/unit)^loss s * L * (1+A))
  filter_upwards [eventually_gt_atTop 0,lim.eventually (gt_mem_nhds zero_lt_one)] with m hm h
  refine le_trans (le_of_eq ?_) (le_of_lt h)
  unfold width
  linear_combination (L*(1+A)) * TorusConsistency.ratio s 1 hm

def diff (m : ℕ) (x y : Phase) :=
  dH s C (TorusModes.filter m x) - dH s C (TorusModes.filter m y) -
    hessian s C y (TorusModes.filter m (x-y))

variable {U : ℝ → Phase} {T : ℝ}

/-- The polynomial cost of duality cancels against the tube width.
Only the smoothness of the unfiltered Hamiltonian near the compact
reference and a high norm of the reference enter this estimate. -/
theorem uniform (cont : ContinuousOn U (Icc (-T) T))
    (ok : ∀ t, |t| ≤ T → U t ∈ region (system s C))
    (high : Bounded U T (1 + loss s)) :
    ∀ᶠ m in atTop, ∀ t, |t| ≤ T → ∀ x : Phase, ‖x - U t‖ ≤ width s m →
      TorusConsistency.cost s m ^ 2 * ‖diff s C m x (U t)‖ ≤ ‖x - U t‖ := by
  obtain ⟨a,L,ha,hL,h⟩ := neighbourhood s C (isCompact_Icc.image_of_continuousOn cont)
    (by rintro _ ⟨t,ht,rfl⟩; exact ok t (abs_le.mpr ht))
  obtain ⟨A,hA,reg⟩ := high
  have tiny : Tendsto (fun m => width s m * (1+A)) atTop (𝓝 0) := by
    simpa only [zero_mul] using (shrinks s).mul_const (1+A)
  filter_upwards [eventually_gt_atTop 0,absorb s L A,tiny.eventually (gt_mem_nhds ha)]
    with m hm cut δ
  intro t ht x close
  have hp := widthPos s hm
  have h₁ : ‖TorusModes.filter m (U t) - U t‖ ≤ width s m * A := by
    obtain ⟨y,e,hy⟩ := reg t ht
    rw [e]
    exact (cutoff hm _ _).trans (mul_le_mul_of_nonneg_left hy hp.le)
  have h₂ : ‖TorusModes.filter m x - TorusModes.filter m (U t)‖ ≤ ‖x - U t‖ := by
    rw [← dist_eq_norm,← dist_eq_norm]
    exact nonexpansive m x _
  have h₃ : ‖TorusModes.filter m x - U t‖ ≤ width s m * (1+A) := by
    rw [mul_one_add]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (h₂.trans close) h₁)
  have h₄ := remainder s C δ hL (h (U t) ⟨t,abs_le.mp ht,rfl⟩)
    (h₁.trans (by rw [mul_one_add]; exact le_add_of_nonneg_left hp.le)) h₃
  rw [diff,map_sub (TorusModes.filter _)]
  refine (mul_le_mul_of_nonneg_left h₄ (sq_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact (mul_le_of_le_one_left (norm_nonneg _) cut).trans h₂

end Gravity.TorusTaylor
