module
public import Gravity.ClockPrincipalAction

/-! Velocity derivative of the second Taylor coefficient. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff
open Jet (smooth adjoint partialGrad partialHess evaluate)
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {b : Patch → B} {v : Patch → X} {P : B → ℝ} {J : Prolongation B}
  {N M : Patch → ℝ}
variable [FiniteDimensional ℝ B] {H : B → X → ℝ} {z : B}

def inertia (H : B → X → ℝ) (z : B) := fderiv ℝ (fderiv ℝ (lagrangian (H z))) 0

theorem quadraticForm (h : Regular H z) (w : X) :
    quadratic H (z,w) = inertia H z w w / 2 := by
  have e : slice (scaled H) 2 (z,w) = radial 2 (lagrangian (H z)) w :=
    stageEq (smoothScaled h w) 2
  rw [quadratic,e,diagonal (legendre h.analytic h.even h.hessian).1,iteratedFDeriv_two_apply]
  rfl

omit [FiniteDimensional ℝ B] in
theorem inertiaSymm (h : Regular H z) (w u : X) : inertia H z w u = inertia H z u w :=
  ((legendre h.analytic h.even h.hessian).1.contDiffAt (n := 2)).isSymmSndFDerivAt
    (by simp) w u

theorem inertiaDerivative (h : Regular H z) (w u : X) :
    fderiv ℝ (quadratic H) (z,w) (0,u) = inertia H z w u := by
  let A := inertia H z
  have b : HasFDerivAt (fun y => quadratic H (z,y))
      ((fderiv ℝ (quadratic H) (z,w)).comp (ContinuousLinearMap.inr ℝ B X)) w :=
    (((regularQuadratic h w).differentiableAt (by simp)).hasFDerivAt.comp w
      ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id (𝕜 := ℝ) w)))
  have d := (A.hasFDerivAt.clm_apply (hasFDerivAt_id (𝕜 := ℝ) w)).mul_const (2:ℝ)⁻¹
  have eq : (fun y => quadratic H (z,y)) = fun y => A y (id y) * (2:ℝ)⁻¹ := by
    funext y
    rw [quadraticForm h,div_eq_mul_inv]
    rfl
  rw [eq] at b
  have e := congrArg (fun f : X →L[ℝ] ℝ => f u) (b.unique d)
  change fderiv ℝ (quadratic H) (z,w) (0,u) = (2:ℝ)⁻¹ * (A w u + A u w) at e
  rw [e]
  unfold A
  rw [inertiaSymm h u w]
  ring

end Gravity.ClockRecursion
