module
public import Gravity.ClockExtendedOrders
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! Pass to the limit in the auxiliary linear equation. Both the
incoming and outgoing filters lose one inverse power of the cutoff
against the next uniform bound. -/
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
variable {Y : ℕ → ℝ → Phase} {F : ℕ → ℝ → Phase} {g w : ℝ → Phase}

theorem filterLimit (h : TendstoUniformlyOn F g atTop T.closed)
    (reg : ContinuousOn w T.closed) (eq : ∀ t ∈ T.closed, smoother 1 (w t) = g t) :
    TendstoUniformlyOn (fun m t => TorusModes.filter m (F m t)) g atTop T.closed := by
  obtain ⟨K,b⟩ := isCompact_Icc.exists_bound_of_continuousOn reg
  have l : Tendsto (fun k => tail 1 k * K) atTop (𝓝 0) := by
    simpa only [zero_mul] using (TorusTail.small one_pos).mul_const K
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε he => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h _ (half_pos he),
    l.eventually (gt_mem_nhds (half_pos he)),eventually_gt_atTop 0] with m d e hm t ht
  have p := (TorusTail.cutoff hm 1 (w t)).trans_lt
    ((mul_le_mul_of_nonneg_left (b t ht) (ClockTangent.tailNonneg 1 m)).trans_lt e)
  rw [eq t ht,← dist_eq_norm,dist_comm] at p
  exact (dist_triangle _ (TorusModes.filter m (g t)) _).trans_lt
    ((add_lt_add p ((nonexpansive m (g t) (F m t)).trans_lt (d t ht))).trans_eq (add_halves _))

theorem vary (h : TendstoUniformlyOn F g atTop T.closed) {M : ℝ → Op Phase}
    (c : ContinuousOn M T.closed) :
    TendstoUniformlyOn (fun m t => M t (F m t)) (fun t => M t (g t)) atTop T.closed := by
  obtain ⟨K,b⟩ := isCompact_Icc.exists_bound_of_continuousOn c
  have k : 0 ≤ K := (norm_nonneg _).trans (b 0 T.zero)
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε he => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h (ε/(K+1)) (by positivity)] with m e t ht
  have p := (lt_div_iff₀' (by positivity)).mp (e t ht)
  rw [dist_eq_norm] at p
  rw [dist_eq_norm,← map_sub]
  exact ((M t).le_of_opNorm_le ((b t ht).trans (le_add_of_nonneg_right one_pos.le)) _).trans_lt p

def slope (L : ℕ → ℝ → Op Phase) (Y : ℕ → ℝ → Phase) (r : ℕ) (t : ℝ) :=
  L r t (Y (r+1) t)

theorem Bundle.cont (b : Bundle s C T U L) (r : ℕ) : ContinuousOn (L r) T.closed :=
  fun _ ht => (b.operators.time _ _ ht).continuousAt.continuousWithinAt

theorem Bundle.ideal (b : Bundle s C T U L) (y : Limit T v Y) (r : ℕ) :
    TendstoUniformlyOn (fun m t => embed r m
      (ClockApprox.matrix s m (TorusTaylor.hessian s C (U t)) (v m t)))
        (slope L Y r) atTop T.closed := by
  have d : TendstoUniformlyOn (fun m t => filtered (r+1) m (v m t)) (Y (r+1)) atTop T.closed :=
    filterLimit (y.strong _) (y.continuous _) (fun t ht => y.lower ht _ 1)
  have e := vary d (b.cont r)
  have l : ∀ t ∈ T.closed, smoother 1 (slope L Y (r+1) t) = slope L Y r t := by
    intro t ht
    rw [slope,b.operators.lower ht,y.lower ht]
    rfl
  have f := filterLimit e ((b.cont (r+1)).clm_apply (y.continuous (r+1+1))) l
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε he => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp f ε he] with m g t ht
  rw [b.operators.law r m t ht]
  exact g t ht

end Gravity.ClockExtension
