module
public import Gravity.ClockTangentDistance

/-! Cauchy convergence, using a single coarse comparison for all fine
trajectories. No compactness extraction or continuum evolution is assumed. -/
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

theorem uniformLimit {Y : ℕ → ℝ → Phase} (cauchy : UniformCauchySeqOn Y atTop T.closed) :
    ∃ W, TendstoUniformlyOn Y W atTop T.closed := by
  classical
  refine ⟨fun t => limUnder atTop (fun m => Y m t),
    cauchy.tendstoUniformlyOn_of_tendsto (fun t ht => ?_)⟩
  exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (cauchy.cauchySeq ht))

theorem convergence (hb : 0 ≤ b) (hc : 0 ≤ c) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (reg : ∀ t, t ∈ T.closed → ‖hessian s C (U t)‖ ≤ K)
    (st : ∀ᶠ m in atTop, Stable s (linear s C (Z m)) T b c)
    (ok : ∀ᶠ m in atTop, Controlled s C T U (Z m))
    (path : ∀ᶠ m in atTop, Moves s C (Z m) T (v m))
    (high : ∀ᶠ m in atTop, ∀ t, t ∈ T.closed → ‖embed (s+(2+loss s)) m (v m t)‖ ≤ A)
    (ha : a ∈ T.closed) (start : Tendsto (fun m => embed s m (v m a)) atTop (𝓝 x)) :
    ∃ W, TendstoUniformlyOn (fun m t => embed s m (v m t)) W atTop T.closed := by
  apply uniformLimit
  apply Metric.uniformCauchySeqOn_iff.mpr
  intro ε hε
  let F := Real.sqrt b * factor b c T
  have hF : 0 ≤ F := by unfold F factor; positivity
  have lim : Tendsto (fun m => F * dist (embed s m (v m a)) x) atTop (𝓝 0) := by
    simpa only [dist_self,mul_zero] using (start.dist (tendsto_const_nhds (x := x))).const_mul F
  have p := lim.eventually (gt_mem_nhds (show 0 < ε/8 by positivity))
  obtain ⟨m,hm,h₁,h₂,h₃,h₄,h₅⟩ := ((eventually_gt_atTop 0).and (st.and (ok.and
    (path.and (p.and ((gapLimit s T K A b c).eventually
      (gt_mem_nhds (show 0 < ε/4 by positivity)))))))).exists
  have close : ∀ᶠ k in atTop, ∀ t, t ∈ T.closed →
      dist (embed s k (v k t)) (embed s m (v m t)) < ε/2 := by
    filter_upwards [eventually_ge_atTop (2*m),ok,path,high,p] with k hk u l j d
    intro t ht
    refine (distance s C hm hk hb hc hK hA h₁ reg u h₂ l h₃ j ha ht).trans_lt ?_
    have e := mul_le_mul_of_nonneg_left
      (dist_triangle_right (embed s k (v k a)) (embed s m (v m a)) x) hF
    rw [mul_add] at e
    have part : F * dist (embed s k (v k a)) (embed s m (v m a)) < ε/4 := by
      change F * dist (embed s k (v k a)) x < ε/8 at d
      change F * dist (embed s m (v m a)) x < ε/8 at h₄
      linarith
    change gap s m T K A b c 0 < ε/4 at h₅
    unfold F at part
    simp only [gap] at h₅ ⊢
    linarith
  obtain ⟨N,hN⟩ := eventually_atTop.1 close
  refine ⟨N,fun k hk l hl t ht => ?_⟩
  exact (dist_triangle_right _ _ (embed s m (v m t))).trans_lt
    ((add_lt_add (hN k hk t ht) (hN l hl t ht)).trans_eq (add_halves _))
end Gravity.ClockTangent
