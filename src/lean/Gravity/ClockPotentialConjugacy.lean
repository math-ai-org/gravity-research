module
public import Gravity.ClockPotentialConstants

/-! The Hessian at rest now gives the derivative at every velocity.
Consequently the tensor reading determines the actual momentum, even
when the scalar gradient vanishes at the measured site. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff
open Jet (smooth adjoint partialGrad partialHess evaluate Triple Second)

namespace Potential
open Jet (Spatial firstJet secondJet hessianJet gradientJet)
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {π : B →L[ℝ] Site} {C : Coefficients} {H : B → X → ℝ} {q : SectionData B}
variable {Ω : Set B} {z y : B}
variable [FiniteDimensional ℝ B] {D : Set X} {P : X}
namespace chartRange
variable (r : chartRange π C H Ω) (op : IsOpen Ω) (hz : z ∈ Ω)
  (con : IsPreconnected D) (zero : 0 ∈ D) (ha : AnalyticOnNhd ℝ (H z) D) (hp : P ∈ D)

include r op hz

theorem globalForm (v : X) :
    C.closed (π z) v = C.energy (π z) + quadratic H (z,v) := by
  rw [r.secondOrder op hz,Coefficients.closed,Coefficients.energy,Coefficients.kinetic]
  simp only [r.coupling op hz,r.derivative op hz]
  ring

theorem globalRate (v w : X) :
    fderiv ℝ (C.closed (π z)) v w = inertia H z v w := by
  have d := (regularQuadratic (r.regular hz) v).differentiableAt (by simp)
  have t := (d.hasFDerivAt.comp (f := fun y : X => (z,y)) v
    ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id (𝕜 := ℝ) v))).const_add (C.energy (π z))
  have e : C.closed (π z) = fun y => C.energy (π z) + (quadratic H ∘ fun u => (z,u)) y :=
    funext (r.globalForm op hz)
  rw [e,t.fderiv]
  exact inertiaDerivative (r.regular hz) v w

include con zero ha hp

theorem conjugacy (w : X) :
    (∑ i, P i * w i) = inertia H z (momentum (H z) P) w := by
  have e := (r.closedClass op hz con zero ha hp).1
  rw [← r.globalRate op hz, pairing]
  exact Finset.sum_congr rfl fun i _ => by rw [← congrFun e i]; rfl

theorem halfPair :
    H z P = (∑ i, P i * momentum (H z) P i) / 2 - C.energy (π z) := by
  have h := (r.closedClass op hz con zero ha hp).2
  rw [h,r.globalForm op hz,quadraticForm (r.regular hz),← r.conjugacy op hz con zero ha hp]
  ring

theorem scalarMomentum :
    let w := momentum (H z) P
    P 6 = volumeAt (π z).1 * (C.e ((π z).1 6) * tr (upper (π z).1) (tensor w) +
      (2 * deriv C.e ((π z).1 6) - 2*C.c ((π z).1 6)) * w 6) := by
  let w := momentum (H z) P
  have a : inertia H z w (axis 6) = P 6 := by
    rw [← r.conjugacy op hz con zero ha hp]
    simp [axis,Pi.single_apply,mul_ite]
  have b : inertia H z (axis 6) (axis 6) =
      2 * volumeAt (π z).1 * (deriv C.e ((π z).1 6) - C.c ((π z).1 6)) := by
    have h := r.secondOrder op hz (axis 6)
    rw [quadraticForm (r.regular hz),C.scalarKinetic] at h
    linarith
  obtain ⟨q,e,_,m,_⟩ := r z hz
  have t := m.mixed q.inside w
  rw [e,b,a] at t
  change P 6 = _ * (_ * tr _ (tensor w) + _ * w 6)
  rw [t]
  ring

end chartRange
end Potential
end Gravity.ClockRecursion
