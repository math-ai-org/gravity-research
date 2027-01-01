module
public import Gravity.ClockExtendedFlow

/-! Uniform convergence at every fixed order. First choose a common
frequency window using the next Sobolev bound, then use convergence of
the low modes inside that window. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockExtension
open TorusModes TorusScheme TorusLegendre TorusEmbedding TorusConsistency
open TorusRealization TorusPhysical TorusLocalAtlas TorusDensityHessian
open ClockApprox (Operators Fast RegularSeed)
open ClockTangent (Stable Controlled linear coarse)
open SpatialEnergy (Op)
open Set Filter Topology LegendreFlow
open scoped ContDiff
attribute [local instance] InnerProductSpace.rclikeToReal
variable {s n m : ℕ} {C : TorusLegendre.Coefficients} {T : Slab} {B : ℝ}
  {U : ℝ → Phase} {A : TorusDensity.Atlas s C B} {hs : 3 ≤ s}
  {profile : TorusScheme.Profile} [TorusScheme.Coding profile]
  {L : ℕ → ℝ → Op Phase} {Z : ∀ m, ℝ → Modes m} {t a : ℝ}
open TorusConcrete (model)
open TorusDynamical (lift)
open TorusSpacetime (Field)
open TorusTail (smoother)
variable {X : Field} {I : Set ℝ}
open ClockTangent (Moves projectLower)
open ClockLinearODE (existsFlow)
open TorusTail (tail)
variable {v : ∀ m, ℝ → Modes m} {x : Phase} {r : ℕ}

theorem upgrade {Y : ℝ → Phase}
    (lo : TendstoUniformlyOn (fun m t => embed s m (v m t)) Y atTop T.closed)
    (hi : Uniform (s+r+1) T v) :
    ∃ W, TendstoUniformlyOn (fun m t => embed (s+r) m (v m t)) W atTop T.closed := by
  obtain ⟨K,hK,h⟩ := hi
  apply ClockTangent.uniformLimit
  apply Metric.uniformCauchySeqOn_iff.mpr
  intro ε he
  have e : 0 < ε/3 := by positivity
  have l : Tendsto (fun k => tail 1 k * K) atTop (𝓝 0) := by
    simpa only [zero_mul] using (TorusTail.small one_pos).mul_const K
  obtain ⟨k,hk,b⟩ := ((eventually_gt_atTop 0).and (l.eventually (gt_mem_nhds e))).exists
  have u := TorusOrders.ratePos
  have w : 0 < (TorusOrders.rate*k)^r := by positivity
  obtain ⟨N,d⟩ := eventually_atTop.mp h
  obtain ⟨M,f⟩ := Metric.uniformCauchySeqOn_iff.mp lo.uniformCauchySeqOn
    (ε/3 / (TorusOrders.rate*k)^r) (by positivity)
  have cut (m : ℕ) (hm : N ≤ m) (t : ℝ) (ht : t ∈ T.closed) :
      dist (hard k (embed (s+r) m (v m t))) (embed (s+r) m (v m t)) < ε/3 := by
    have p := (TorusTail.projection hk 1 (embed (s+r+1) m (v m t))).trans
      (mul_le_mul_of_nonneg_left (d m hm t ht) (ClockTangent.tailNonneg 1 k))
    rw [TorusOrders.lowerEmbed] at p
    rw [dist_eq_norm]; exact p.trans_lt b
  refine ⟨max N M, fun m hm j hj t ht => ?_⟩
  obtain ⟨m₁,m₂⟩ := max_le_iff.mp hm
  obtain ⟨j₁,j₂⟩ := max_le_iff.mp hj
  have g := TorusOrders.cost hk r (embed (s+r) m (v m t) - embed (s+r) j (v j t))
  rw [map_sub,map_sub,TorusOrders.lowerEmbed,TorusOrders.lowerEmbed,
    ← dist_eq_norm,← dist_eq_norm] at g
  have mid := g.trans_lt ((lt_div_iff₀' w).mp (f m m₂ j j₂ t ht))
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add
    ((dist_comm _ _).trans_lt (cut m m₁ t ht))
    ((dist_triangle _ _ _).trans_lt (add_lt_add mid (cut j j₁ t ht)))).trans_eq (by ring))

structure Limit (T : Slab) (v : ∀ m, ℝ → Modes m) (Y : ℕ → ℝ → Phase) : Prop where
  strong : ∀ r, TendstoUniformlyOn (fun m t => embed r m (v m t)) (Y r) atTop T.closed
  continuous : ∀ r, ContinuousOn (Y r) T.closed

theorem Bundle.all (b : Bundle (2*n) C T U L) (path : Run (2*n) C U T a x v)
    (ha : a ∈ T.closed) (hx : RegularSeed x) : ∃ Y, Limit T v Y := by
  obtain ⟨W,w⟩ := b.limit path ha hx
  have ex (r : ℕ) : ∃ Y, TendstoUniformlyOn (fun m t => embed r m (v m t)) Y atTop T.closed := by
    obtain ⟨z,e⟩ := upgrade (r := r) w (b.uniform path ha hx (2*n+r+1))
    rw [add_comm (2*n) r] at e
    have p := (smoother (2*n)).uniformContinuous.comp_tendstoUniformlyOn e
    exact ⟨smoother (2*n) ∘ z,by simpa only [Function.comp_def,TorusOrders.lowerEmbed] using p⟩
  choose Y y using ex
  refine ⟨Y,y,fun r => (y r).continuousOn ?_⟩
  exact (path.mono fun m d => (embed r m).continuous.comp_continuousOn
    (show ContinuousOn (v m) T.closed from fun t ht =>
      (d.1 t ht).continuousAt.continuousWithinAt)).frequently

variable {Y : ℕ → ℝ → Phase}

theorem Limit.lower (h : Limit T v Y) (ht : t ∈ T.closed) (r j : ℕ) :
    smoother j (Y (r+j) t) = Y r t := by
  have p := ((smoother j).continuous.tendsto _).comp ((h.strong (r+j)).tendsto_at ht)
  simp only [Function.comp_def,TorusOrders.lowerEmbed] at p
  exact tendsto_nhds_unique p ((h.strong r).tendsto_at ht)

theorem Limit.start (h : Limit T v Y) (path : Run s C U T a x v)
    (ha : a ∈ T.closed) : Y 0 a = x := by
  refine tendsto_nhds_unique ((h.strong 0).tendsto_at ha) ((seed 0 x).congr' ?_)
  filter_upwards [path] with m e
  rw [e.2]
end Gravity.ClockExtension
