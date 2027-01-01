module
public import Gravity.ClockTangentContinuum

/-! A common finite-band perturbation is a smooth datum at every
resolution, even when the seed is specified only in the energy norm. -/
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

def follow (s : ℕ) (C : Coefficients) (Z : ∀ m, ℝ → Modes m) (T : Slab)
    (a : ℝ) (u : ∀ m, Modes m) (m : ℕ) (t : ℝ) : Modes m := by
  classical
  exact if sol : Trajectory (chart m) (domain (system s C) s m)
      (restricted (resolution s C) m) (Z m) T then
    (propagator ((resolution s C).smooth m) sol).between a (u m) t
  else 0

variable {u : ∀ m, Modes m} {r d : ℕ}

theorem follows (tr : FiniteFlow s C Z T) (ha : a ∈ T.closed) (u : ∀ m, Modes m) :
    ∀ᶠ m in atTop, Moves s C (Z m) T (follow s C Z T a u m) ∧ follow s C Z T a u m a = u m := by
  filter_upwards [tr] with m sol
  let F := propagator ((resolution s C).smooth m) sol
  have eq : follow s C Z T a u m = F.between a (u m) := by
    ext t; simp only [follow,dite_eq_left sol,F]
  rw [eq]
  exact ⟨F.moves a (u m),F.right ha _⟩

theorem projectLower (r d m : ℕ) (x : Phase) :
    project r m (smoother d x) = project (r+d) m x := by
  apply embedInj r m
  rw [partialSum,← TorusOrders.lowerEmbed r d m,partialSum]
  have f (y : H) : multiplier (mask m) (maskBound m) (lower d y) =
      lower d (multiplier (mask m) (maskBound m) y) := (TorusEquation.commute _ _ _ _).symm
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ H H).injective (Prod.ext (f x.fst) (f x.snd))

def seed (r k : ℕ) (x : Phase) (m : ℕ) := project r m (hard k x)

theorem seedImage (hr : r ≤ s) (m k : ℕ) (x : Phase) :
    embed s m (seed r k x m) = hard m (embed s k (project r k x)) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [seed,← partialSum r k x,← TorusOrders.lowerEmbed r d k,projectLower,partialSum]

theorem seedLimit (hr : r ≤ s) (k : ℕ) (x : Phase) :
    Tendsto (fun m => embed s m (seed r k x m)) atTop (𝓝 (embed s k (project r k x))) := by
  simp only [seedImage s hr]
  exact hardApprox _

theorem smoothSeed (h : 6 ≤ 2*n) (nz : B ≠ 0) (sol : Evolution B D T X)
    (tr : FiniteFlow (2*n) (model B h) Z T)
    (rates : Spectral (2*n) (TorusDynamical.lift B h X) Z T)
    (ha : a ∈ T.closed) (hr : r ≤ 2*n) (k : ℕ) (x : Phase) :
    let v := follow (2*n) (model B h) Z T a (seed r k x)
    ∃ W, TendstoUniformlyOn (fun m t => embed (2*n) m (v m t)) W atTop T.closed := by
  intro v
  have e := follows _ _ tr ha (seed r k x)
  let q := 2*n+(2+loss (2*n))
  let A := ‖embed q k (project r k x)‖
  refine physicalLimit h nz sol tr rates (e.mono (fun _ h => h.1)) ha
    ((seedLimit _ hr k x).congr' ?_) (show 0 ≤ A by unfold A; positivity) ?_
  · filter_upwards [e] with m f
    exact congrArg _ f.2.symm
  filter_upwards [e] with m f
  dsimp only [v]
  rw [f.2,seedImage _ (show r ≤ 2*n+(2+loss (2*n)) by omega)]
  exact ((hard m).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _)
    (liftContract (fun _ => contract _)))
end Gravity.ClockTangent
