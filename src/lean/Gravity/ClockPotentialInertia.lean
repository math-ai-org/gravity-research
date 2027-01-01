module
public import Gravity.ClockPotentialModel

/-! Assemble the first and second symbols on arbitrary velocities
from the coordinate directions. -/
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

namespace Coefficients
variable (C : Coefficients)

theorem firstExpand (p : Site) (w : X) (i : I) :
    ∑ a, C.first p (axis a) i * w a = C.first p w i := by
  have h : ((0,firstJet (tensor w) (w 6) (gradientJet i),0) : Site) =
      ∑ a, w a • ((0,firstJet (tensor (axis a)) (axis a 6) (gradientJet i),0) : Site) := by
    ext <;> simp [Prod.fst_sum,Prod.snd_sum,firstJet,tensor,axis,Pi.single_apply,
      Finset.sum_apply,ite_apply,mul_ite]
    ring
  unfold first
  rw [h,map_sum]
  simp only [map_smul,smul_eq_mul,mul_comm]

theorem secondExpand {p : Site} (hp : (metric p.1).PosDef) (w : X) (i j : I) :
    ∑ a, C.second p (axis a) i j * w a = C.second p w i j := by
  let T := fun u : X => ((0,0,secondJet (tensor u) (u 6) (hessianJet i j)) : Site)
  have h : T w = ∑ a, w a • T (axis a) := by
    ext <;> simp [T,Prod.fst_sum,Prod.snd_sum,secondJet,tensor,axis,Pi.single_apply,
      Finset.sum_apply,ite_apply,mul_ite]
    ring
  have d := (C.smoothEnergy (p := p) hp).differentiableAt (by simp)
  have s (v : X) : C.second p v i j = fderiv ℝ C.energy p (T v) :=
    (C.secondDerivative d v i j).symm
  simp only [s,h,map_sum,map_smul,smul_eq_mul,mul_comm]

end Coefficients

variable [FiniteDimensional ℝ B] {x : Patch}
namespace Model
variable (m : Model π C H q)

include m in
theorem tensorInertia (hx : x ∈ q.O) (w : X) (T : Matrix3) (s : sym T) :
    inertia H (q.b x) w (Geometry.encode T 0) =
      ∑ i, ∑ j, C.second (π (q.b x)) w i j * T i j := by
  rw [m.tensorLaw hx w T s]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← C.secondExpand (m.positive x) w i j,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

end Model
end Potential
end Gravity.ClockRecursion
