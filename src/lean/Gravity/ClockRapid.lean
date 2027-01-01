module
public import Gravity.TorusTaylor

/-! Uniform rapid convergence along a compact time interval. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockApprox
open TorusModes TorusEmbedding TorusLegendre TorusConsistency
open TorusScheme TorusTail Filter Set LegendreFlow
open scoped Topology ContDiff
variable {T : Slab} {t : ℝ}
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {X : ℕ → ℝ → E} {Y : ℕ → ℝ → F} {x : ℝ → E} {y : ℝ → F}

def Fast (T : Slab) (X : ℕ → ℝ → E) (x : ℝ → E) :=
  ∀ k : ℕ, 0 < k → ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ m in atTop, ∀ t, t ∈ T.closed →
    ‖X m t - x t‖ ≤ K / (m:ℝ)^k

theorem Fast.small (h : Fast T X x) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ m in atTop, ∀ t ∈ T.closed, ‖X m t - x t‖ < a := by
  obtain ⟨K,_,hk⟩ := h 1 one_pos
  have lim := tendsto_const_nhds (x := K) |>.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [hk,lim.eventually (gt_mem_nhds ha)] with m hm e t ht
  exact (hm t ht).trans_lt (by rwa [pow_one])

theorem Fast.limit (h : Fast T X x) (ht : t ∈ T.closed) :
    Tendsto (fun m => X m t) atTop (𝓝 (x t)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [h.small he] with m hm
  rw [dist_eq_norm]
  exact hm t ht

theorem Fast.prod (h : Fast T X x) (g : Fast T Y y) :
    Fast T (fun m t => (X m t,Y m t)) (fun t => (x t,y t)) := by
  intro k hk
  obtain ⟨A,ha,u⟩ := h k hk
  obtain ⟨B,hb,v⟩ := g k hk
  refine ⟨A+B,by positivity,?_⟩
  filter_upwards [u,v] with m p q t ht
  rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,add_div]
  exact max_le ((p t ht).trans (le_add_of_nonneg_right (by positivity)))
    ((q t ht).trans (le_add_of_nonneg_left (by positivity)))

theorem Fast.loss (h : Fast T X x) (d : ℕ) (L : ℝ) (hL : 0 ≤ L)
    (bound : ∀ᶠ m in atTop, ∀ t ∈ T.closed,
      ‖Y m t - y t‖ ≤ L * (m:ℝ)^d * ‖X m t - x t‖) : Fast T Y y := by
  intro k hk
  obtain ⟨K,hK,hk⟩ := h (d+k) (by omega)
  refine ⟨L*K,by positivity,?_⟩
  filter_upwards [hk,bound,eventually_gt_atTop 0] with m e b hm t ht
  refine (b t ht).trans ((mul_le_mul_of_nonneg_left (e t ht) (by positivity)).trans_eq ?_)
  rw [pow_add]
  field_simp

theorem Fast.smooth [NormedSpace ℝ E] [NormedSpace ℝ F] (h : Fast T X x)
    (cx : ContinuousOn x T.closed) {f : E → F} (reg : ∀ t ∈ T.closed, ContDiffAt ℝ 1 f (x t)) :
    Fast T (fun m t => f (X m t)) (fun t => f (x t)) := by
  let K := x '' T.closed
  have compact : IsCompact K := isCompact_Icc.image_of_continuousOn cx
  have near (z : K) : ∃ V : Set E, ∃ L : NNReal,
      IsOpen V ∧ z.val ∈ V ∧ LipschitzOnWith L f V := by
    obtain ⟨t,ht,eq⟩ := z.prop
    obtain ⟨L,U,hu,lip⟩ := (reg t ht).exists_lipschitzOnWith
    exact ⟨interior U,L,isOpen_interior,eq ▸ mem_interior_iff_mem_nhds.mpr hu,
      lip.mono interior_subset⟩
  choose V L op mem lip using near
  obtain ⟨A,cover⟩ := compact.elim_finite_subcover V op
    (fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,mem _⟩)
  have c : K ⊆ ⋃ i : A, V i.val := by
    intro z hz
    obtain ⟨i,hi,u⟩ := mem_iUnion₂.mp (cover hz)
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,u⟩
  obtain ⟨a,ha,small⟩ := lebesgue_number_lemma_of_metric compact (fun i : A => op i.val) c
  apply h.loss 0 (∑ i ∈ A, (L i : ℝ)) (Finset.sum_nonneg (fun _ _ => by positivity))
  filter_upwards [h.small ha] with m hm t ht
  obtain ⟨i,hi⟩ := small (x t) ⟨t,ht,rfl⟩
  rw [pow_zero,mul_one]
  exact ((lip i.val).norm_sub_le (hi (Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hm t ht)))
    (hi (Metric.mem_ball_self ha))).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := fun z => (L z : ℝ)) (fun _ _ => by positivity) i.property)
      (norm_nonneg _))

theorem Fast.filter {U : ℝ → Phase} {Z : ℕ → ℝ → Phase}
    (h : Fast T Z U) (high : ∀ d, Bounded U T d) :
    Fast T (fun m t => TorusModes.filter m (Z m t)) U := by
  intro k hk
  obtain ⟨K,hK,g⟩ := h k hk
  obtain ⟨A,hA,reg⟩ := high k
  have u := TorusGradient.unitPos
  refine ⟨K + A / TorusGradient.unit^k,by positivity,?_⟩
  filter_upwards [g,eventually_gt_atTop 0] with m e hm t ht
  rw [add_div]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (TorusModes.filter m (U t)) _).trans
    (add_le_add ?_ ?_)
  · rw [← dist_eq_norm]
    exact (nonexpansive m _ _).trans (by rw [dist_eq_norm]; exact e t ht)
  obtain ⟨z,eq,b⟩ := reg t ht
  rw [eq]
  refine (cutoff hm _ _).trans ((mul_le_mul_of_nonneg_left b ?_).trans_eq ?_)
  · unfold tail; positivity
  unfold tail
  rw [mul_pow]
  field_simp
end Gravity.ClockApprox
