module
public import Gravity.ClockExtendedDynamics

/-! A common smooth seed at an arbitrary time on the extended slab.
Only the auxiliary linear equation is solved on the extension. -/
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

def Run (s : ℕ) (C : TorusLegendre.Coefficients) (U : ℝ → Phase) (T : Slab)
    (a : ℝ) (x : Phase) (v : ∀ m, ℝ → Modes m) :=
  ∀ᶠ m in atTop, Moves s C (samplesAt s U m) T (v m) ∧ v m a = project 0 m x

theorem Bundle.run (b : Bundle s C T U L) (ha : a ∈ T.closed) (x : Phase) :
    ∃ v, Run s C U T a x v := by
  let D := fun m => linear s C (samplesAt s U m)
  have ex (m : ℕ) : ∃ v, ContinuousOn (D m) T.closed →
      Moves s C (samplesAt s U m) T v ∧ v a = project 0 m x := by
    by_cases reg : ContinuousOn (D m) T.closed
    · obtain ⟨F⟩ := existsFlow reg
      exact ⟨F.between a (project 0 m x),fun _ => ⟨F.moves _ _,F.right ha _⟩⟩
    exact ⟨0,fun h => (reg h).elim⟩
  choose w g using ex
  refine ⟨w,?_⟩
  filter_upwards [band b.high b.continuous b.regular] with m h
  apply g
  intro t ht
  have c := (ClockHamilton.smoothTwo ((TorusLimit.resolution s C).smooth m) (h t ht)).fderiv_right
    (m := 0) (by norm_num)
  exact c.continuousAt.comp_continuousWithinAt
    ((coarse s m).continuous.comp_continuousOn b.continuous t ht)

def Uniform (r : ℕ) (T : Slab) (v : ∀ m, ℝ → Modes m) :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ m in atTop, ∀ t ∈ T.closed, ‖embed r m (v m t)‖ ≤ K

theorem projectSeed (r m : ℕ) (y : Phase) :
    project 0 m (smoother r y) = project r m y := by
  simpa only [zero_add] using projectLower 0 r m y

theorem Bundle.uniform (b : Bundle s C T U L) (path : Run s C U T a x v)
    (ha : a ∈ T.closed) (hx : RegularSeed x) (r : ℕ) : Uniform r T v := by
  obtain ⟨y,e⟩ := hx (2*r)
  obtain ⟨p,q,hp,hq,st⟩ := b.control r
  have init : ∀ᶠ m in atTop, ‖embed (2*r) m (v m a)‖ ≤ ‖y‖ := by
    filter_upwards [path] with m h
    rw [h.2,← e,projectSeed,partialSum]
    exact ((hard m).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _)
      (liftContract (fun _ => contract _)))
  obtain ⟨K,hK,g⟩ := ClockTangent.highBound s C (2*r) hp hq st (path.mono fun _ d => d.1)
    ha (norm_nonneg _) init
  refine ⟨‖smoother r‖*K,by positivity,?_⟩
  filter_upwards [g] with m d t ht
  rw [← TorusOrders.lowerEmbed r r,← two_mul]
  exact ((smoother r).le_opNorm _).trans (mul_le_mul_of_nonneg_left (d t ht) (norm_nonneg _))

theorem Bundle.controlled (b : Bundle s C T U L) :
    ∀ᶠ m in atTop, Controlled s C T U (samplesAt s U m) := by
  filter_upwards [band b.high b.continuous b.regular,
    ClockTangent.close _ C (rates b.high s) b.high b.continuous b.regular (s+1)] with m d e
  exact fun t ht => ⟨d t ht,e t ht⟩

theorem Bundle.limit (b : Bundle (2*n) C T U L) (path : Run (2*n) C U T a x v)
    (ha : a ∈ T.closed) (hx : RegularSeed x) :
    ∃ W, TendstoUniformlyOn (fun m t => embed (2*n) m (v m t)) W atTop T.closed := by
  obtain ⟨y,e⟩ := hx (2*n)
  obtain ⟨p,q,hp,hq,st⟩ := b.control n
  obtain ⟨K,hK,g⟩ := ClockTangent.compactControl _ _ b.continuous b.regular
  obtain ⟨M,hM,d⟩ := b.uniform path ha hx (2*n+(2+loss (2*n)))
  refine ClockTangent.convergence _ _ hp hq hK hM g st b.controlled
    (path.mono fun _ h => h.1) d ha ((seed (2*n) y).congr' ?_)
  filter_upwards [path] with m h
  rw [h.2,← e,projectSeed]
end Gravity.ClockExtension
