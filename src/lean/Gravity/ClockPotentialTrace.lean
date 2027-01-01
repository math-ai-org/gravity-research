module
public import Gravity.ClockPotentialSeries

/-! The trace direction tests the scalar coupling without choosing
a normal frame or assuming an equation for the trace momentum. -/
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

variable {u : X}

def covariant (u : X) : Matrix3 := fun i j => metric u i j
def traceAxis (u : X) : X := Geometry.encode (covariant u) 0

theorem covSym (u : X) : sym (covariant u) := by
  intro i j
  simp [covariant,metric,symmetric u j i]

theorem traceTensor (u : X) : tensor (traceAxis u) = covariant u := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [tensor,traceAxis,Geometry.encode,slot,covariant,metric]

theorem traceScalar (u : X) : traceAxis u 6 = 0 := rfl

theorem leftInv (p : (metric u).PosDef) (i j : I) :
    ∑ a, upper u i a * covariant u a j = if i = j then 1 else 0 := by
  have h := Matrix.nonsing_inv_mul (metric u) (isUnit_iff_ne_zero.mpr p.det_pos.ne')
  simpa only [Matrix.mul_apply,Matrix.one_apply,upper,covariant] using
    congrArg (fun M : Matrix I I ℝ => M i j) h

theorem traceMetric (p : (metric u).PosDef) : tr (upper u) (covariant u) = 3 := by
  have e (i : I) : ∑ j, upper u i j * covariant u i j = 1 := by
    simp_rw [covSym u i]
    simp [leftInv p]
  simp [tr,e,I]

theorem raiseMetric (p : (metric u).PosDef) (i j : I) :
    raised (upper u) (covariant u) i j = upper u i j := by
  unfold raised
  rw [Finset.sum_comm]
  have h (a b : I) : upper u i a * upper u j b * covariant u a b =
      upper u j b * (upper u i a * covariant u a b) := by ring
  simp only [h,← Finset.mul_sum,leftInv p]
  simp [mul_ite,upperSym u j i]

theorem Coefficients.traceSecond (C : Coefficients) {p : Site}
    (hp : (metric p.1).PosDef) (i j : I) :
    C.second p (traceAxis p.1) i j =
      -4 * volumeAt p.1 * C.b (p.1 6) * upper p.1 i j := by
  rw [second,principalAt,principal,traceTensor,traceScalar,traceMetric hp,raiseMetric hp]
  ring

variable [FiniteDimensional ℝ B] {x : Patch}
namespace Model
variable (m : Model π C H q)

include m in
theorem traceMixed (hx : x ∈ q.O) :
    inertia H (q.b x) (traceAxis (π (q.b x)).1) (axis 6) =
      3 * volumeAt (π (q.b x)).1 * C.e ((π (q.b x)).1 6) := by
  rw [m.mixed hx,traceTensor,traceScalar,traceMetric (m.positive x)]
  ring

end Model
end Potential
end Gravity.ClockRecursion
