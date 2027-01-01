module
public import Gravity.ClockTangentDefect

/-! Compare two true finite tangent paths on the entire slab, with
independent initial data at a common insertion time. -/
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

def linear (s : ℕ) (C : Coefficients) {m : ℕ} (q : ℝ → Modes m) :=
  linearization (restricted (resolution s C) m) q

def Moves {m : ℕ} (q : ℝ → Modes m) (T : Slab) (v : ℝ → Modes m) :=
  ∀ t, t ∈ T.closed → HasDerivAt v (linear s C q t (v t)) t

def Controlled (s : ℕ) (C : Coefficients) (T : Slab) (U : ℝ → Phase)
    {m : ℕ} (q : ℝ → Modes m) :=
  ∀ t, t ∈ T.closed → q t ∈ domain (system s C) s m ∧
    cost (s+1) m ^ 2 * ‖hessian s C (filtered s m (q t))-hessian s C (U t)‖ ≤ 1

def gap (s m : ℕ) (T : Slab) (K A b c ε : ℝ) :=
  let d := tail (2+loss s) m * A
  d + (Real.sqrt b * (d + ε) + defect s m K A) * factor b c T

theorem gapLimit (s : ℕ) (T : Slab) (K A b c : ℝ) :
    Tendsto (fun m => gap s m T K A b c 0) atTop (𝓝 0) := by
  have e := (small (show 0 < 2 + loss s by omega)).mul_const A
  simpa only [zero_mul,mul_zero,zero_add,add_zero,gap] using
    e.add (((e.const_mul (Real.sqrt b)).add (vanishes s K A)).mul_const (factor b c T))

theorem distance (hm : 0 < m) (hk : 2*m ≤ k) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hK : 0 ≤ K) (hA : 0 ≤ A)
    (st : Stable s (linear s C q) T b c)
    (reg : ∀ t, t ∈ T.closed → ‖hessian s C (U t)‖ ≤ K)
    (fine : Controlled s C T U z) (low : Controlled s C T U q)
    {v : ℝ → Modes k} {w : ℝ → Modes m}
    (dv : Moves s C z T v) (dw : Moves s C q T w)
    (high : ∀ t, t ∈ T.closed → ‖embed (s+(2+loss s)) k (v t)‖ ≤ A)
    {t : ℝ} (ha : a ∈ T.closed) (ht : t ∈ T.closed) :
    dist (embed s k (v t)) (embed s m (w t)) ≤
      gap s m T K A b c (dist (embed s k (v a)) (embed s m (w a))) := by
  let W := (coarse s m).comp (embed s k)
  let u := fun r => W (v r) - w r
  let l := fun r => W (linear s C z r (v r)) - linear s C q r (w r)
  have du (r : ℝ) (hr : r ∈ T.closed) : HasDerivAt u (l r) r :=
    (W.hasFDerivAt.comp_hasDerivAt r (dv r hr)).sub (dw r hr)
  have pos : 0 ≤ tail 2 m * (2 + 3*(constant/unit)^(loss s)*K) := by
    have := unitPos
    have := tailNonneg 2 m
    unfold constant
    positivity
  have e (r : ℝ) (hr : r ∈ T.closed) :
      ‖embed s m (l r - linear s C q r (u r))‖ ≤ defect s m K A := by
    obtain ⟨f,h⟩ := fine r hr
    obtain ⟨g,j⟩ := low r hr
    dsimp only [l,u]
    rw [map_sub (linear s C q r),sub_sub_sub_cancel_right]
    exact (residual s C hm hk f g (reg r hr) h j (v r)).trans
      (mul_le_mul_of_nonneg_left (high r hr) pos)
  have cut (r : ℝ) (hr : r ∈ T.closed) :
      dist (embed s m (W (v r))) (embed s k (v r)) ≤ tail (2+loss s) m * A := by
    have p := (cutoff hm (2+loss s) (embed (s+(2+loss s)) k (v r))).trans
      (mul_le_mul_of_nonneg_left (high r hr) (tailNonneg _ _))
    rw [TorusOrders.lowerEmbed] at p
    rw [dist_eq_norm,ContinuousLinearMap.comp_apply,coarseImage]
    exact p
  have h := forced hm hb hc (show 0 ≤ defect s m K A from mul_nonneg pos hA) st du e ha ht
  dsimp only [u] at h
  rw [map_sub,map_sub,← dist_eq_norm,← dist_eq_norm] at h
  refine (dist_triangle _ (embed s m (W (v t))) _).trans (add_le_add
    ((dist_comm _ _).trans_le (cut t ht)) (h.trans ?_))
  exact mul_le_mul_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_left ((dist_triangle _ (embed s k (v a)) _).trans
      (add_le_add (cut a ha) le_rfl)) (Real.sqrt_nonneg _)) le_rfl) (Real.sqrt_nonneg _)
end Gravity.ClockTangent
