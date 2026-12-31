module
public import Gravity.TorusLinear

/-! Recover the linearized Hamiltonian vector field from the velocity
quadratic form and the position variation of the action. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusSymbol
open TorusModes TorusLegendre TorusConsistency TorusTaylor TorusGraph
open Realization Filter Set LegendreFlow SpatialEnergy
open scoped Topology ContDiff

variable (s : ℕ) (C : Coefficients) {y : Phase}

def change (y h : Phase) :=
  (C.kinetic y.fst).inverse (h.snd - fderiv ℝ C.kinetic y.fst h.fst (velocity C y)
    - fderiv ℝ C.mixed y.fst h.fst)

theorem nearby (hy : y.fst ∈ chartRegion s C) :
    ∀ᶠ z : Phase in 𝓝 y, admissible s C z.fst := by
  have n : ∀ᶠ z : Phase in 𝓝 y, z.fst ∈ chartRegion s C :=
    (WithLp.fstL 2 ℝ H H).continuous.continuousAt (isOpen_interior.mem_nhds hy)
  exact n.mono fun _ h => interior_subset h

theorem velocityDerivative (hy : y.fst ∈ chartRegion s C) (h : Phase) :
    fderiv ℝ (velocity C) y h = change C y h := by
  have a : admissible s C y.fst := interior_subset hy
  have dq := (WithLp.fstL 2 ℝ H H).hasFDerivAt (x := y)
  have dp := (WithLp.sndL 2 ℝ H H).hasFDerivAt (x := y)
  have dk := (a.1.differentiableAt (by simp)).hasFDerivAt.comp y dq
  have dm := (a.2.1.differentiableAt (by simp)).hasFDerivAt.comp y dq
  have dv := ((smoothVelocity s C a).differentiableAt (by simp)).hasFDerivAt
  have e := (dk.clm_apply dv).add dm
  have eq := dp.unique (e.congr_of_eventuallyEq (by
    filter_upwards [nearby s C hy] with z hz
    exact (solve C (x := z) hz.2.2.2.1 _).mp rfl))
  have p := DFunLike.congr_fun eq h
  change h.snd = C.kinetic y.fst (fderiv ℝ (velocity C) y h) +
    fderiv ℝ C.kinetic y.fst h.fst (velocity C y) + fderiv ℝ C.mixed y.fst h.fst at p
  symm
  apply a.2.2.2.1.inverse_apply_eq.mpr
  rw [p]
  abel

def positionVariation (y h : Phase) (u : H) :=
  fderiv ℝ (fderiv ℝ (action s C)) (y.fst,velocity C y) (h.fst,change C y h) (u,0)

theorem second (hy : y.fst ∈ chartRegion s C) (h w : Phase) :
    hessian s C y h w = pair s w.snd (change C y h) - positionVariation s C y h w.fst := by
  have a : admissible s C y.fst := interior_subset hy
  have dq := (WithLp.fstL 2 ℝ H H).hasFDerivAt (x := y)
  have dv := ((smoothVelocity s C a).differentiableAt (by simp)).hasFDerivAt
  have da : ContDiffAt ℝ 1 (fderiv ℝ (action s C)) (y.fst,velocity C y) :=
    (smoothAction s C a _).fderiv_right (by simp)
  have dH' : ContDiffAt ℝ 1 (dH s C) y := (smoothEnergy s C a).fderiv_right (by simp)
  have lhs := (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp y
    (dH'.differentiableAt one_ne_zero).hasFDerivAt
  have dz := (da.differentiableAt one_ne_zero).hasFDerivAt.comp y (dq.prodMk dv)
  have rhs := ((pair s w.snd).hasFDerivAt.comp y dv).sub
    ((ContinuousLinearMap.apply ℝ ℝ (w.fst,(0:H))).hasFDerivAt.comp y dz)
  have eq := lhs.unique (rhs.congr_of_eventuallyEq (by
    filter_upwards [nearby s C hy] with z hz
    exact LegendreFlow.derivative (system s C) (TorusLegendre.regular s C (x := z) hz) w))
  have p := DFunLike.congr_fun eq h
  change hessian s C y h w = pair s w.snd (fderiv ℝ (velocity C) y h) -
    fderiv ℝ (fderiv ℝ (action s C)) (y.fst,velocity C y)
      (h.fst,fderiv ℝ (velocity C) y h) (w.fst,0) at p
  rw [velocityDerivative s C hy] at p
  exact p

open TorusGradient

/-- If the velocity and its three distributional derivatives belong to
the same coefficient space, the velocity has one extra Sobolev order.
The reconstruction only uses bounded operators on that space. -/
theorem assemble (v : H) (d : Fin 3 → H)
    (hd : ∀ i j, d i j = component i j * v (reverse j)) :
    ∃ q : H, lower 1 q = v ∧ ∀ i, gradient i q = d i := by
  let q := lower 1 v - ∑ i, gradient i (d i)
  have lookup (j : Label) : q j = factor 1 j * v j := by
    have sum : (∑ i, gradient i (d i) : H) j = -(frequency j ^ 2) * (v j / factor 1 j) := by
      rw [FunLike.coe_sum,Finset.sum_apply,← symbolSquare,← Finset.sum_neg_distrib,Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [coeff,hd,show reverse (reverse j) = j by change (- -j.1,j.2) = j; simp]
      have opp : component i (reverse j) = -component i j := by simp [component,reflect]
      rw [opp,TorusGradient.ratio]
      ring
    have sq : factor 1 j ^ 2 = 1 + frequency j ^ 2 := by
      rw [factor,pow_one,weight,Real.sq_sqrt (by positivity)]
    change lower 1 v j - (∑ i, gradient i (d i) : H) j = _
    rw [sum,lower,applyMul]
    have p := TorusModes.pos 1 j
    field_simp
    linear_combination -v j * sq
  refine ⟨q,lp.ext (funext fun j => ?_),fun i => lp.ext (funext fun j => ?_)⟩
  · rw [lower,applyMul,lookup,inv_mul_cancel_left₀ (TorusModes.pos _ _).ne']
  · rw [coeff,lookup,hd,TorusGradient.ratio,show factor 1 (reverse j) = factor 1 j by
      simp [factor,weight,frequency,reflect]]
    have p := TorusModes.pos 1 j
    field_simp

/-- Tests of an operator in the independent slots for the velocity,
its spatial derivatives and the force. The force only uses position
variations of the original action. -/
def Slots (y h : Phase) (X : G) :=
  X (some none) = change C y h ∧
  (∀ i j, X (some (some i)) j = component i j * change C y h (reverse j)) ∧
  ∀ u, pair s (X none) (lower 1 u) = positionVariation s C y h u

theorem represent (hy : y.fst ∈ chartRegion s C) {h : Phase} {X : G}
    (test : Slots s C y h X) :
    ∃ v : Phase, (∀ w, symplectic s v w = hessian s C y h w) ∧ lift v = X := by
  obtain ⟨q,hq,dq⟩ := assemble (change C y h) (fun i => X (some (some i))) test.2.1
  refine ⟨WithLp.toLp 2 (q,X none),fun w => ?_,?_⟩
  · change pair s w.snd (lower 1 q) - pair s (X none) (lower 1 w.fst) = _
    rw [second s C hy,hq,test.2.2]
  · apply PiLp.ext
    rintro (_|(_|i))
    · rfl
    · exact hq.trans test.1.symm
    · exact dq i

theorem hessianForm (hy : y.fst ∈ chartRegion s C) {A : Fin 3 → Op G} {R : Op G}
    (slots : ∀ h d, TorusLinear.Gradients h d →
      Slots s C y h ((∑ i, A i (d i)) + R (lift h))) :
    TorusLinear.HessianForm s C y A R :=
  fun h d hd => represent s C hy (slots h d hd)

end Gravity.TorusSymbol
