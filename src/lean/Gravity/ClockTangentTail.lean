module
public import Gravity.ClockTangentProjection

/-! Bounds uniform in the finer resolution. The square cost is for
symplectic duality on the coarse band only. -/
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

theorem tailNonneg (d m : ℕ) : 0 ≤ tail d m := by
  have := unitPos
  unfold tail
  positivity

theorem tailMono (d : ℕ) (hm : 0 < m) (h : m ≤ k) : tail d k ≤ tail d m := by
  have := unitPos
  unfold tail
  rw [← one_div,← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (by exact_mod_cast h) this.le) _

theorem penalty (hm : 0 < m) (h : m ≤ k) {a : ℝ} (ha : 0 ≤ a)
    (e : cost (s+1) k ^ 2 * a ≤ 1) :
    cost s m ^ 2 * a ≤ tail 2 m := by
  have u := unitPos
  have z : 0 < constant := by unfold constant; positivity
  rw [tail,← one_div,le_div_iff₀ (by positivity)]
  have h₁ : cost s m ≤ cost s k :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (by exact_mod_cast h) z.le) _
  have h₂ : unit*m ≤ constant*k := mul_le_mul (by unfold constant; linarith)
    (by exact_mod_cast h) (by positivity) z.le
  have e' : (cost s m * (unit*m))^2 ≤ cost (s+1) k ^ 2 := by
    have r : cost (s+1) k = cost s k * (constant*k) := pow_succ _ _
    rw [r]
    exact pow_le_pow_left₀ (mul_nonneg (costPos _ _) (by positivity))
      (mul_le_mul h₁ h₂ (by positivity) (costPos _ _)) _
  rw [mul_right_comm]
  rw [mul_pow] at e'
  exact (mul_le_mul_of_nonneg_right e' ha).trans e

theorem smoothNorm (r : ℕ) (x : Phase) : ‖smoother r x‖ ≤ ‖x‖ :=
  ((smoother r).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _)
    (liftContract (fun _ => contract _)))

theorem filterNorm (m : ℕ) (x : Phase) : ‖TorusModes.filter m x‖ ≤ ‖x‖ :=
  ((TorusModes.filter m).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (filterOp m))

theorem doubleCut {r : ℕ} (hm : 0 < m) (h : m ≤ k) (x : Phase) :
    ‖TorusModes.filter k (smoother r x) -
      TorusModes.filter m (TorusModes.filter m (smoother r x))‖ ≤ 3 * tail r m * ‖x‖ := by
  let y := smoother r x
  have a := (cutoff (hm.trans_le h) r x).trans (mul_le_mul_of_nonneg_right
    (tailMono r hm h) (norm_nonneg _))
  have b := cutoff hm r x
  have c := (filterNorm m (TorusModes.filter m y - y)).trans b
  rw [map_sub,norm_sub_rev] at c
  refine (norm_sub_le_norm_sub_add_norm_sub _ y _).trans (add_le_add a
    ((norm_sub_le_norm_sub_add_norm_sub _ (TorusModes.filter m y) _).trans
      (add_le_add ((norm_sub_rev _ _).trans_le b) c)) |>.trans_eq ?_)
  ring
end Gravity.ClockTangent
