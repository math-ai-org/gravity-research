module
public import Gravity.ClockPotentialDivergence

/-! The scalar coefficient follows from the velocity Hessian and the
actual derivative of the Laplacian coupling. -/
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
variable [FiniteDimensional ℝ B] {x : Patch}
namespace Model
variable (m : Model π C H q)

include m in
theorem scalarProduct (hx : x ∈ q.O) (a : At (π ∘ q.b) q.g x) (k : I) :
    inertia H (q.b x) (axis 6) (axis 6) * q.g.u x k =
      volumeAt (π (q.b x)).1 * (2*deriv C.e ((π (q.b x)).1 6) - 2*C.c ((π (q.b x)).1 6)) *
        q.g.u x k := by
  have h := m.scalarLaw hx (axis 6) k (a.symmetricΓ k)
  have r (l : Fin 7) : axis 6 l = if l = 6 then 1 else 0 := by
    simp [axis,Pi.single_apply]
  simp only [r,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at h
  have d := a.scalarDiv C k
  simp only [Function.comp_apply] at d
  have t : (∑ i, ∑ j, C.second (π (q.b x)) (axis 6) i j * q.g.Γ x k i j) =
      volumeAt (π (q.b x)).1 * (C.e ((π (q.b x)).1 6) *
        Coefficients.contraction (π (q.b x)) k) := by
    rw [a.connection]
    simp only [C.secondScalar,Function.comp_apply,Coefficients.contraction,mul_assoc,Finset.mul_sum]
  rw [h,d,t,C.firstScalar (m.positive x),a.slope]
  simp only [Function.comp_apply]
  ring

include m in
theorem scalarInertia (hx : x ∈ q.O) (a : At (π ∘ q.b) q.g x)
    (live : ∃ k, q.g.u x k ≠ 0) :
    inertia H (q.b x) (axis 6) (axis 6) =
      volumeAt (π (q.b x)).1 * (2*deriv C.e ((π (q.b x)).1 6) - 2*C.c ((π (q.b x)).1 6)) := by
  obtain ⟨k,nz⟩ := live
  exact mul_right_cancel₀ nz (m.scalarProduct hx a k)

end Model
end Potential
end Gravity.ClockRecursion
