module
public import Gravity.ClockPotentialMass
public import Gravity.ClockPotentialInertia

/-! Reconstruct the velocity quadratic form from the two independent
readings. The only spatial information still used is a nonzero slope. -/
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

theorem split (w : X) :
    w = Geometry.encode (tensor w) 0 + w 6 • axis 6 := by
  ext i
  fin_cases i <;> simp [Geometry.encode,tensor,slot,axis]

def normSq (A K : Matrix3) := ∑ i, ∑ j, raised A K i j * K i j

namespace Coefficients
variable (C : Coefficients)

def kinetic (u w : X) :=
  let A := upper u
  let K := tensor w
  let φ := u 6
  volumeAt u * (C.b φ * (normSq A K - tr A K ^ 2) +
    C.e φ * tr A K * w 6 + (deriv C.e φ - C.c φ) * (w 6)^2)

theorem contractionScalar (p : Site) (T : Matrix3) :
    (∑ i, ∑ j, C.second p (axis 6) i j * T i j) =
      volumeAt p.1 * C.e (p.1 6) * tr (upper p.1) T := by
  simp only [secondScalar,tr,Finset.mul_sum,mul_assoc]

theorem contractionTensor (p : Site) (w : X) :
    (∑ i, ∑ j, C.second p w i j * tensor w i j) =
      volumeAt p.1 * (2 * C.b (p.1 6) *
        (normSq (upper p.1) (tensor w) - tr (upper p.1) (tensor w) ^ 2) +
          C.e (p.1 6) * w 6 * tr (upper p.1) (tensor w)) := by
  rw [sq,normSq]
  generalize h : tr (upper p.1) (tensor w) = d
  conv_rhs => arg 2; arg 1; arg 2; arg 2; arg 2; rw [← h,tr]
  conv_rhs => arg 2; arg 2; arg 2; rw [← h,tr]
  simp only [second,principalAt,principal,h,Finset.mul_sum,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Coefficients

variable [FiniteDimensional ℝ B] {x : Patch}
namespace Model
variable (m : Model π C H q)

include m in
theorem mixed (hx : x ∈ q.O) (w : X) :
    inertia H (q.b x) w (axis 6) =
      volumeAt (π (q.b x)).1 * C.e ((π (q.b x)).1 6) * tr (upper (π (q.b x)).1) (tensor w) +
        w 6 * inertia H (q.b x) (axis 6) (axis 6) := by
  rw [inertiaSymm (q.regular m.configuration x)]
  conv_lhs => arg 2; rw [split w]
  rw [map_add,map_smul,smul_eq_mul,m.tensorInertia hx _ _ (symmetric w),C.contractionScalar]

include m in
theorem secondOrder (hx : x ∈ q.O) (a : At (π ∘ q.b) q.g x)
    (live : ∃ k, q.g.u x k ≠ 0) (w : X) :
    quadratic H (q.b x,w) = C.kinetic (π (q.b x)).1 w := by
  rw [quadraticForm (q.regular m.configuration x)]
  conv_lhs => arg 1; arg 2; rw [split w]
  rw [map_add,map_smul,smul_eq_mul,m.tensorInertia hx w _ (symmetric w),C.contractionTensor,
    m.mixed hx,m.scalarInertia hx a live, Coefficients.kinetic]
  dsimp only
  ring

end Model
end Potential
end Gravity.ClockRecursion
