module
public import Gravity.ClockTangentInverse

/-! Consistency against the unfiltered variational equation. Smoothness
of a candidate perturbation is used only for the spectral tail. -/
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

structure Weak (s : ℕ) (C : Coefficients) (T : Slab) (U Y : ℝ → Phase) : Prop where
  smooth : Bounded Y T (2+loss s)
  equation : ∀ t, t ∈ T.closed → ∃ V, HasDerivAt Y V t ∧
    ∀ w, symplectic s V w = hessian s C (U t) (Y t) w

theorem limitDefect (hm : 0 < m) {R Q : Hess} (b : ‖R‖ ≤ K)
    (g : cost (s+1) m ^ 2 * ‖Q-R‖ ≤ 1) (x : Phase) :
    let y := smoother (2+loss s) x
    cost s m ^ 2 * ‖R y - Q (TorusModes.filter m (TorusModes.filter m y))‖ ≤
      defect s m K ‖x‖ := by
  intro y
  let v := Q (TorusModes.filter m (TorusModes.filter m y))
  have cont : Continuous (fun p : Phase => cost s m ^ 2 * ‖R p - v‖) := by fun_prop
  refine le_of_tendsto (cont.continuousAt.tendsto.comp (filterApprox y)) ?_
  filter_upwards [eventually_ge_atTop m] with k hk
  exact defectBound s hm hk b (P := R) (by
    rw [show R-R = 0 from sub_self R,show ‖(0 : Hess)‖ = 0 from norm_zero (E := Hess),mul_zero]; exact zero_le_one) g x

theorem residualWeak (hm : 0 < m) {z : Modes m} (hz : z ∈ domain (system s C) s m)
    {R : Hess} (b : ‖R‖ ≤ K)
    (g : cost (s+1) m ^ 2 * ‖hessian s C (filtered s m z)-R‖ ≤ 1)
    {y v : Phase} (law : ∀ w, symplectic s v w = R y w)
    (sm : ∃ x, y = smoother (2+loss s) x ∧ ‖x‖ ≤ A) :
    ‖embed s m (coarse s m v - tangentOp s C m z (coarse s m y))‖ ≤ defect s m K A := by
  obtain ⟨x,rfl,hx⟩ := sm
  have e : defect s m K ‖x‖ ≤ defect s m K A := by
    have := unitPos
    have := tailNonneg 2 m
    have := (norm_nonneg R).trans b
    exact mul_le_mul_of_nonneg_left hx (by unfold constant; positivity)
  refine (dual _ _ ?_).trans ((limitDefect s hm b g x).trans e)
  intro w
  rw [map_sub,map_sub]
  change symplectic s (embed s m (coarse s m v)) (embed s m w) -
    symplectic s (embed s m (tangentOp s C m z (coarse s m _))) (embed s m w) = _
  rw [coarseImage,TorusEquation.adjoint,law,form,tangentOp,restrictedForm s C hz]
  simp only [filtered,ContinuousLinearMap.comp_apply,coarseImage]
  rfl
variable {Y : ℝ → Phase}

theorem compareWeak (hm : 0 < m) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (st : Stable s (linear s C q) T b c)
    (reg : ∀ t, t ∈ T.closed → ‖hessian s C (U t)‖ ≤ K)
    (ok : Controlled s C T U q)
    (law : Weak s C T U Y)
    (sm : ∀ t, t ∈ T.closed → ∃ x, Y t = smoother (2+loss s) x ∧ ‖x‖ ≤ A)
    {w : ℝ → Modes m} (dw : Moves s C q T w) (ha : a ∈ T.closed)
    (init : w a = coarse s m (Y a)) {t : ℝ} (ht : t ∈ T.closed) :
    dist (TorusModes.filter m (Y t)) (embed s m (w t)) ≤
      defect s m K A * factor b c T := by
  let u := fun t => coarse s m (Y t) - w t
  let v := fun t => coarse s m (deriv Y t) - linear s C q t (w t)
  have du (l : ℝ) (hl : l ∈ T.closed) : HasDerivAt u (v l) l := by
    obtain ⟨r,d,_⟩ := law.equation l hl
    unfold v
    rw [d.deriv]
    exact ((coarse s m).hasFDerivAt.comp_hasDerivAt l d).sub (dw l hl)
  have err (l : ℝ) (hl : l ∈ T.closed) :
      ‖embed s m (v l - linear s C q l (u l))‖ ≤ defect s m K A := by
    obtain ⟨r,d,h⟩ := law.equation l hl
    unfold u v
    rw [d.deriv,map_sub (linear s C q l),sub_sub_sub_cancel_right]
    exact residualWeak _ _ hm (ok l hl).1 (reg l hl) (ok l hl).2 h (sm l hl)
  have e := forced hm hb hc ((norm_nonneg _).trans (err a ha)) st du err ha ht
  have z : u a = 0 := sub_eq_zero.mpr init.symm
  rw [z,map_zero,norm_zero,mul_zero,zero_add] at e
  rw [dist_eq_norm,← coarseImage s,← map_sub]
  exact e

theorem weakLimit (hb : 0 ≤ b) (hc : 0 ≤ c)
    (st : ∀ᶠ m in atTop, Stable s (linear s C (Z m)) T b c)
    (reg : ∀ t, t ∈ T.closed → ‖hessian s C (U t)‖ ≤ K)
    (ok : ∀ᶠ m in atTop, Controlled s C T U (Z m))
    (tr : FiniteFlow s C Z T) (law : Weak s C T U Y)
    (ha : a ∈ T.closed) {t : ℝ} (ht : t ∈ T.closed) :
    evolution s C Z T s a (Y a) t = Y t := by
  let u := fun m => coarse s m (Y a)
  have path := follows s C tr ha u
  have start : Tendsto (fun m => embed s m (follow s C Z T a u m a)) atTop (𝓝 (Y a)) := by
    refine (filterApprox _).congr' ?_
    filter_upwards [path] with m h
    rw [h.2]
    exact (coarseImage _ _ _).symm
  refine identifies s C tr hb hc st (path.mono fun _ h => h.1) ha start ht ?_
  obtain ⟨A,_,high⟩ := law.smooth
  have lim := ((vanishes s K A).mul_const (factor b c T)).add
    (tendsto_iff_dist_tendsto_zero.mp (filterApprox (Y t)))
  rw [zero_mul,zero_add] at lim
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [eventually_gt_atTop 0,st,ok,path] with m hm e k l
  have z := compareWeak s C hm hb hc e reg k law high l.1 ha l.2 ht
  exact (dist_triangle _ (TorusModes.filter m (Y t)) _).trans
    (add_le_add ((dist_comm _ _).trans_le z) le_rfl)
end Gravity.ClockTangent
