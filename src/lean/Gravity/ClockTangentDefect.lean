module
public import Gravity.ClockTangentTail

/-! A resolution-independent consistency estimate for a finer solution
tested against the coarse equation. Only its initial data will have to
be smooth. -/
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

abbrev Hess := Phase →L[ℝ] Phase →L[ℝ] ℝ

def defect (s m : ℕ) (K A : ℝ) :=
  tail 2 m * (2 + 3*(constant/unit)^(loss s)*K) * A

theorem vanishes (s : ℕ) (K A : ℝ) : Tendsto (fun m => defect s m K A) atTop (𝓝 0) := by
  simpa only [zero_mul] using! ((small (show 0 < 2 by decide)).mul_const
    (2 + 3*(constant/unit)^(loss s)*K)).mul_const A

theorem defectBound (hm : 0 < m) (h : m ≤ k) {R P Q : Hess} {K : ℝ}
    (b : ‖R‖ ≤ K) (f : cost (s+1) k ^ 2 * ‖P-R‖ ≤ 1)
    (g : cost (s+1) m ^ 2 * ‖Q-R‖ ≤ 1) (x : Phase) :
    let y := smoother (2+loss s) x
    cost s m ^ 2 * ‖P (TorusModes.filter k y) -
      Q (TorusModes.filter m (TorusModes.filter m y))‖ ≤ defect s m K ‖x‖ := by
  intro y
  let v := TorusModes.filter k y
  let w := TorusModes.filter m (TorusModes.filter m y)
  have a : ‖v‖ ≤ ‖x‖ := (filterNorm _ _).trans (smoothNorm _ _)
  have d : ‖w‖ ≤ ‖x‖ := (filterNorm _ _).trans ((filterNorm _ _).trans (smoothNorm _ _))
  have err (u : Phase) (D : Hess) (hu : ‖u‖ ≤ ‖x‖) (small : cost s m ^ 2 * ‖D‖ ≤ tail 2 m) :
      cost s m ^ 2 * ‖D u‖ ≤ tail 2 m * ‖x‖ := by
    refine (mul_le_mul_of_nonneg_left ((D.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hu (norm_nonneg _))) (sq_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right small (norm_nonneg _)
  have mid := (R.le_of_opNorm_le b (v-w)).trans
    (mul_le_mul_of_nonneg_left (doubleCut (r := 2+loss s) hm h x) ((norm_nonneg R).trans b))
  have eq : P v - Q w = (P-R) v + R (v-w) - (Q-R) w := by
    change P v - Q w = P v - R v + R (v-w) - (Q w - R w)
    rw [map_sub]
    abel
  rw [eq]
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    (add_le_add (norm_add_le _ _) le_rfl)) (sq_nonneg _)).trans ?_
  rw [mul_add,mul_add]
  refine (add_le_add (add_le_add (err v _ a (penalty s hm h (norm_nonneg (P-R)) f))
    (mul_le_mul_of_nonneg_left mid (sq_nonneg _)))
    (err w _ d (penalty s hm le_rfl (norm_nonneg (Q-R)) g))).trans_eq ?_
  unfold defect
  linear_combination (3*K*‖x‖) * TorusConsistency.ratio s 2 hm

theorem residual (hm : 0 < m) (hk : 2*m ≤ k) {z : Modes k} {q : Modes m}
    (hz : z ∈ domain (system s C) s k) (hq : q ∈ domain (system s C) s m)
    {R : Hess} {K : ℝ} (b : ‖R‖ ≤ K)
    (f : cost (s+1) k ^ 2 * ‖hessian s C (filtered s k z)-R‖ ≤ 1)
    (g : cost (s+1) m ^ 2 * ‖hessian s C (filtered s m q)-R‖ ≤ 1)
    (v : Modes k) :
    ‖embed s m (coarse s m (embed s k (tangentOp s C k z v)) -
      tangentOp s C m q (coarse s m (embed s k v)))‖ ≤
        defect s m K ‖embed (s+(2+loss s)) k v‖ := by
  have a := defectBound s hm (show m ≤ k by omega) b f g (embed (s+(2+loss s)) k v)
  simp only [TorusOrders.lowerEmbed] at a
  refine (dual _ _ ?_).trans a
  intro w
  rw [map_sub,map_sub]
  change symplectic s _ (embed s m w) -
    symplectic s (embed s m (tangentOp s C m q (coarse s m (embed s k v)))) (embed s m w) = _
  rw [coarseLaw s C hk hz,form,tangentOp,restrictedForm s C hq]
  simp only [filtered,ContinuousLinearMap.comp_apply,coarseImage]
  rfl
end Gravity.ClockTangent
