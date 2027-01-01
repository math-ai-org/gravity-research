module
public import Gravity.ClockTangentSeed

/-! Extension by density to energy data. Only the finite initial
perturbations have to converge, at the order of the claimed conclusion. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockTangent
open TorusModes TorusEmbedding TorusLegendre TorusConsistency
open TorusScheme TorusTail TorusTaylor Filter Set LegendreFlow
open scoped Topology ContDiff
variable (s : ℕ) (C : Coefficients) {U : ℝ → Phase} {T : Slab} {Z : ∀ m, ℝ → Modes m}
open TorusLimit Realization SpinRealization ClockHamilton
open scoped ComplexInnerProductSpace
attribute [local instance] InnerProductSpace.rclikeToReal
variable {profile : TorusScheme.Profile} [TorusScheme.Coding profile] {m : ℕ}
variable {k : ℕ} {x y : Phase}
open TorusDynamical TorusRealization
open TorusGradient (unit unitPos)
variable {a b c K A : ℝ} {q : ℝ → Modes m} {z : ℝ → Modes k}
variable {v : ∀ m, ℝ → Modes m}
open TorusFromData (Evolution)
open TorusSpacetime (Field)
open TorusCauchy (Data)
open TorusConcrete (model)
variable {n : ℕ} {B : ℝ} {D : Data} {X : Field}
variable {r : ℕ} {u : ∀ m, Modes m} {w : ∀ m, ℝ → Modes m}

theorem lowerDistance (hr : r ≤ s) (x : Modes m) (y : Modes k) :
    dist (embed r m x) (embed r k y) ≤ dist (embed s m x) (embed s k y) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [dist_eq_norm,dist_eq_norm,← TorusOrders.lowerEmbed r d m,
    ← TorusOrders.lowerEmbed r d k,← map_sub]
  exact smoothNorm _ _

theorem dependence (hm : 0 < m) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (st : Stable r (linear s C q) T b c) {v w : ℝ → Modes m}
    (dv : Moves s C q T v) (dw : Moves s C q T w)
    {t : ℝ} (ha : a ∈ T.closed) (ht : t ∈ T.closed) :
    dist (embed r m (v t)) (embed r m (w t)) ≤
      Real.sqrt b * factor b c T * dist (embed r m (v a)) (embed r m (w a)) := by
  have d (l : ℝ) (hl : l ∈ T.closed) :
      HasDerivAt (fun j => v j - w j) (linear s C q l (v l - w l)) l := by
    rw [map_sub]
    exact (dv l hl).sub (dw l hl)
  have p := forced hm hb hc (le_refl 0) st d (by intro _ _; simp) ha ht
  rw [add_zero,mul_right_comm,map_sub,map_sub,← dist_eq_norm,← dist_eq_norm] at p
  exact p

theorem extend (hr : r ≤ s) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (tr : FiniteFlow s C Z T)
    (st : ∀ᶠ m in atTop, Stable r (linear s C (Z m)) T b c)
    (path : ∀ᶠ m in atTop, Moves s C (Z m) T (v m))
    (ha : a ∈ T.closed) (start : Tendsto (fun m => embed r m (v m a)) atTop (𝓝 x))
    (dense : ∀ k, ∃ W, TendstoUniformlyOn
      (fun m t => embed s m (follow s C Z T a (seed r k x) m t)) W atTop T.closed) :
    ∃ W, TendstoUniformlyOn (fun m t => embed r m (v m t)) W atTop T.closed := by
  apply uniformLimit
  apply Metric.uniformCauchySeqOn_iff.mpr
  intro ε hε
  let F := Real.sqrt b * factor b c T
  have he : 0 < ε/3 := by positivity
  have lim : Tendsto (fun k => F * dist x (hard k x)) atTop (𝓝 0) := by
    simpa only [dist_self,mul_zero] using
      ((tendsto_const_nhds (x := x)).dist (hardApprox x)).const_mul F
  obtain ⟨k,hk⟩ := (lim.eventually (gt_mem_nhds he)).exists
  let w := follow s C Z T a (seed r k x)
  have begin : Tendsto (fun m => embed r m (w m a)) atTop (𝓝 (hard k x)) := by
    refine (hardApprox (hard k x)).congr' ?_
    filter_upwards [follows _ _ tr ha (seed r k x)] with m e
    dsimp only [w]
    rw [e.2,seed,partialSum]
  have close : ∀ᶠ m in atTop, ∀ t, t ∈ T.closed →
      dist (embed r m (v m t)) (embed r m (w m t)) < ε/3 := by
    filter_upwards [eventually_gt_atTop 0,st,path,follows _ _ tr ha (seed r k x),
      ((start.dist begin).const_mul F).eventually (gt_mem_nhds hk)] with m hm f g l d
    exact fun _ ht => (dependence s C hm hb hc f g l.1 ha ht).trans_lt d
  obtain ⟨N,hN⟩ := eventually_atTop.1 close
  obtain ⟨_,h⟩ := dense k
  obtain ⟨M,hM⟩ := Metric.uniformCauchySeqOn_iff.mp h.uniformCauchySeqOn _ he
  refine ⟨max N M,fun m hm l hl t ht => ?_⟩
  obtain ⟨m₁,m₂⟩ := max_le_iff.mp hm
  obtain ⟨l₁,l₂⟩ := max_le_iff.mp hl
  have mid := (lowerDistance s hr (w m t) (w l t)).trans_lt (hM m m₂ l l₂ t ht)
  exact (dist_triangle _ (embed r m (w m t)) _).trans_lt ((add_lt_add (hN m m₁ t ht)
    ((dist_triangle_right _ _ (embed r l (w l t))).trans_lt (add_lt_add mid
      (hN l l₁ t ht)))).trans_eq (by ring))
theorem strong (h : 6 ≤ 2*n) (nz : B ≠ 0) (sol : Evolution B D T X)
    (tr : FiniteFlow (2*n) (model B h) Z T)
    (rates : Spectral (2*n) (TorusDynamical.lift B h X) Z T)
    (path : ∀ᶠ m in atTop, Moves (2*n) (model B h) (Z m) T (v m))
    (ha : a ∈ T.closed) {p : ℕ} (hp : p ≤ n)
    (start : Tendsto (fun m => embed (2*p) m (v m a)) atTop (𝓝 x)) :
    ∃ W, TendstoUniformlyOn (fun m t => embed (2*p) m (v m t)) W atTop T.closed := by
  obtain ⟨b,c,hb,hc,st⟩ := physicalOrders h nz sol tr rates p
  have e : 2*p ≤ 2*n := by omega
  exact extend _ _ e hb hc tr st path ha start (fun k => smoothSeed h nz sol tr rates ha e k x)
end Gravity.ClockTangent
