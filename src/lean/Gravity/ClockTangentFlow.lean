module
public import Gravity.ClockRelated

/-! Two-sided uniqueness for an inhomogeneous background and propagation
of a Hamiltonian variation through a nonlinear coordinate map. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockLie
open SpinRows SpinWave SpinFourier ClockSymbol SpinSymbol ClockBoson
open Set Filter Topology
open scoped ComplexConjugate ComplexInnerProductSpace
variable {ι τ : Type} [Fintype ι] [Fintype τ] {c : ι → ι → ι → ℝ}
open ClockQuadratureTime
variable {σ P : Type} [Fintype σ] [DecidableEq σ] [DecidableEq ι]
  [TopologicalSpace P] (W : Device σ ι P)

variable {T : Slab} {s : ℝ}

theorem equalAtZero {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : ℝ → E →L[ℝ] E) (reg : ContinuousOn A T.closed) (u v : ℝ → E)
    (du : ∀ r ∈ T.closed, HasDerivAt u (A r (u r)) r)
    (dv : ∀ r ∈ T.closed, HasDerivAt v (A r (v r)) r)
    (hs : s ∈ T.closed) (eq : u s = v s) : u 0 = v 0 := by
  obtain ⟨K,h⟩ := isCompact_Icc.exists_bound_of_continuousOn reg
  let w := u - v
  have d (r : ℝ) (hr : r ∈ T.closed) : HasDerivAt w (A r (w r)) r := by
    simpa only [w,Pi.sub_apply,map_sub] using! (du r hr).sub (dv r hr)
  have b (r : ℝ) (hr : r ∈ T.closed) :
      |2 * inner ℝ (w r) (A r (w r))| ≤ 2*K * |‖w r‖^2| := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_of_nonneg (sq_nonneg ‖w r‖)]
    calc
      _ ≤ 2 * (‖w r‖ * (K * ‖w r‖)) := by
        gcongr
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
          ((A r).le_of_opNorm_le (h r hr) _) (norm_nonneg _))
      _ = _ := by ring
  have a := ClockTime.propagate (fun r => ‖w r‖^2)
    (fun r => 2 * inner ℝ (w r) (A r (w r))) (fun r hr => (d r hr).norm_sq)
    b hs T.zero (by simp [w,eq])
  simpa [w,sub_eq_zero] using a

variable {V E : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Q : V → E} {F : E → E} {Y : V → V} {Z v : ℝ → V}

def tangent (Q : V → E) (Z v : ℝ → V) (r : ℝ) := fderiv ℝ Q (Z r) (v r)

theorem tangentODE {r : ℝ} (h : related Q F Y (Z r)) (q : ContDiffAt ℝ 2 Q (Z r))
    (df : DifferentiableAt ℝ F (Q (Z r))) (dy : DifferentiableAt ℝ Y (Z r))
    (dz : HasDerivAt Z (Y (Z r)) r)
    (dv : HasDerivAt v (fderiv ℝ Y (Z r) (v r)) r) :
    HasDerivAt (tangent Q Z v) (fderiv ℝ F (Q (Z r)) (tangent Q Z v r)) r := by
  have d := ((q.fderiv_right (m := 1) (by norm_num)).differentiableAt
    one_ne_zero).hasFDerivAt.comp_hasDerivAt r dz
  unfold tangent
  rw [differential h q df dy,
    (q.isSymmSndFDerivAt (by norm_num)).eq (v r) (Y (Z r)),add_comm]
  exact d.clm_apply dv

theorem transport {Q : V → Space ι} (p : P)
    (q : ∀ t ∈ T.closed, ContDiffAt ℝ 2 Q (Z t))
    (h : ∀ t ∈ T.closed, related Q (gen W) Y (Z t))
    (rel : ∀ t ∈ T.closed, Relations (scaled W.n W.c) (Q (Z t)))
    (dy : ∀ t ∈ T.closed, DifferentiableAt ℝ Y (Z t))
    (dz : ∀ t ∈ T.closed, HasDerivAt Z (Y (Z t)) t)
    (dv : ∀ t ∈ T.closed, HasDerivAt v (fderiv ℝ Y (Z t) (v t)) t)
    (hs : s ∈ T.closed)
    (term : variation W (Q ∘ Z) p s s = tangent Q Z v s) :
    velocity (scaled W.n W.c) (W.F s p) (Q (Z 0)) = fderiv ℝ Q (Z 0) (v 0) := by
  have g : ContDiff ℝ 1 (gen W) := ClockDecode.smooth _ _
  have move (t : ℝ) (ht : t ∈ T.closed) : HasDerivAt (Q ∘ Z) (gen W (Q (Z t))) t := by
    rw [show gen W (Q (Z t)) = _ from (h t ht).self_of_nhds]
    exact ((q t ht).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (dz t ht)
  have cont : ContinuousOn (Q ∘ Z) T.closed := fun t ht =>
    (move t ht).continuousAt.continuousWithinAt
  have e := equalAtZero (T := T) (fun t => fderiv ℝ (gen W) (Q (Z t)))
    ((g.continuous_fderiv one_ne_zero).comp_continuousOn cont)
    (variation W (Q ∘ Z) p s) (tangent Q Z v)
    (fun t ht => linearized W _ p s t (move t ht) (rel t ht))
    (fun t ht => tangentODE (h t ht) (q t ht) (g.differentiable one_ne_zero _)
      (dy t ht) (dz t ht) (dv t ht)) hs term
  simpa only [variation,tangent,sub_zero,Function.comp_apply] using e

end Gravity.ClockLie
