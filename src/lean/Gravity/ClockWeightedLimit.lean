module
public import Gravity.ClockSmearing

/-! Pointwise convergence with a uniform square-summable bound in the
spatial basis. Sums and time-dependent bounded operators preserve it. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockApprox
open TorusModes TorusEmbedding TorusLegendre TorusConsistency
open TorusScheme TorusTail Filter Set LegendreFlow
open scoped Topology ContDiff
variable {T : Slab} {t : ℝ}
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {X : ℕ → ℝ → E} {Y : ℕ → ℝ → F} {x : ℝ → E} {y : ℝ → F}
open ClockHamilton Realization SpinRealization TorusLimit
open scoped ComplexInnerProductSpace
attribute [local instance] InnerProductSpace.rclikeToReal
variable {s m r : ℕ} {C : Coefficients} {Z : ∀ m, ℝ → Modes m}
  {U V W : ℝ → Phase} {profile : TorusScheme.Profile} [TorusScheme.Coding profile]
open TorusDynamical (FiniteFlow)
open TorusRealization (Spectral)

open TorusDynamical (lift)
open TorusSpacetime (Field)
open TorusCauchy (Data)
open TorusFromData (Evolution)
open TorusConcrete (model)
variable {B : ℝ} {D : Data} {R : Field}
open TorusParseval (K volume48)
open TorusParseval (Torus)
open TorusContinuous (realize)
open TorusCoefficients (average)
open ClockLocal (Jet jet)
open ClockSource (reading Background mode)
open ClockCutoff (ratio)
open MeasureTheory
variable (h : 6 ≤ s) {f : Jet → ℝ} {k : K}
variable {A A' : ℕ → K → ℝ → E} {a a' : K → ℝ → E}

structure Good (T : Slab) (A : ℕ → K → ℝ → E) (a : K → ℝ → E) : Prop where
  point : ∀ k t, t ∈ T.closed → Tendsto (fun m => A m k t) atTop (𝓝 (a k t))
  cont : ∀ k, ContinuousOn (a k) T.closed
  bound : ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ m in atTop, ∀ k t, t ∈ T.closed → ‖A m k t‖ ≤ L * ratio k

theorem Good.congr (g : Good T A a)
    (e : ∀ᶠ m in atTop, ∀ k t, t ∈ T.closed → A m k t = A' m k t) :
    Good T A' a := by
  obtain ⟨L,hl,l⟩ := g.bound
  exact ⟨fun k t ht => (g.point k t ht).congr' (e.mono fun _ hm => hm k t ht),
    g.cont,L,hl,by
      filter_upwards [e,l] with m h b k t ht
      rw [← h k t ht]; exact b k t ht⟩

theorem Good.add (g : Good T A a) (d : Good T A' a') :
    Good T (fun m k t => A m k t + A' m k t) (fun k t => a k t + a' k t) := by
  obtain ⟨L,hl,l⟩ := g.bound
  obtain ⟨M,hm,u⟩ := d.bound
  refine ⟨fun k t ht => (g.point k t ht).add (d.point k t ht),
    fun k => (g.cont k).add (d.cont k),L+M,by positivity,?_⟩
  filter_upwards [l,u] with m p q k t ht
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (p k t ht) (q k t ht))

theorem Good.sub (g : Good T A a) (d : Good T A' a') :
    Good T (fun m k t => A m k t - A' m k t) (fun k t => a k t - a' k t) := by
  obtain ⟨L,hl,l⟩ := g.bound
  obtain ⟨M,hm,u⟩ := d.bound
  refine ⟨fun k t ht => (g.point k t ht).sub (d.point k t ht),
    fun k => (g.cont k).sub (d.cont k),L+M,by positivity,?_⟩
  filter_upwards [l,u] with m p q k t ht
  rw [add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (p k t ht) (q k t ht))

theorem Good.map [NormedSpace ℝ E] [NormedSpace ℝ F] (g : Good T A a) {L : ℝ → E →L[ℝ] F} (c : ContinuousOn L T.closed) :
    Good T (fun m k t => L t (A m k t)) (fun k t => L t (a k t)) := by
  obtain ⟨M,hm,b⟩ := g.bound
  obtain ⟨N,e⟩ := isCompact_Icc.exists_bound_of_continuousOn c
  refine ⟨fun k t ht => ((L t).continuous.tendsto _).comp (g.point k t ht),
    fun k => c.clm_apply (g.cont k),max N 0 * M,by positivity,?_⟩
  filter_upwards [b] with m u k t ht
  rw [mul_assoc]
  exact ((L t).le_of_opNorm_le ((e t ht).trans (le_max_left _ _)) _).trans
    (mul_le_mul_of_nonneg_left (u k t ht) (le_max_right _ _))

theorem Good.linear [NormedSpace ℝ E] [NormedSpace ℝ F] (g : Good T A a) (L : E →L[ℝ] F) :
    Good T (fun m k t => L (A m k t)) (fun k t => L (a k t)) :=
  g.map (L := fun _ => L) continuousOn_const

theorem Good.approx (g : Good T A a)
    (small : ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ k t, t ∈ T.closed →
      ‖A' m k t - A m k t‖ ≤ ε * ratio k) : Good T A' a := by
  obtain ⟨L,hL,b⟩ := g.bound
  refine ⟨?_,g.cont,L+1,by positivity,?_⟩
  · intro k t ht
    have d : Tendsto (fun m => A' m k t - A m k t) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε he
      have u := weight k
      filter_upwards [small (ε/(ratio k + 1)) (by positivity)] with m hm
      rw [dist_zero_right]
      refine (hm k t ht).trans_lt ?_
      rw [div_mul_eq_mul_div]
      exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
    simpa only [sub_add_cancel,zero_add] using d.add (g.point k t ht)
  filter_upwards [b,small 1 one_pos] with m u v k t ht
  rw [add_mul,add_comm (L * _)]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add (v k t ht) (u k t ht))

theorem Fast.priced (g : Fast T X x) (r : ℕ) (L : ℝ) (hL : 0 ≤ L)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m in atTop, ∀ t ∈ T.closed, cost r m * L * ‖X m t - x t‖ ≤ ε := by
  obtain ⟨K,hK,b⟩ := g (r+2) (by omega)
  have u := TorusGradient.unitPos
  let c := TorusConsistency.constant^(r+1) * L * K
  have lim := (tendsto_const_nhds (x := c)).div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [b,lim.eventually (gt_mem_nhds he),eventually_gt_atTop 0] with m p q hm t ht
  refine ((mul_le_mul_of_nonneg_left (p t ht) (mul_nonneg (costPos r m) hL)).trans_eq
    (show _ = c / (m:ℝ) from ?_)).trans q.le
  unfold cost c
  rw [mul_pow,pow_succ _ (r+1)]
  field_simp
end Gravity.ClockApprox
