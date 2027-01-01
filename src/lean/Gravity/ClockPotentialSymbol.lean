module
public import Gravity.ClockPotentialSmooth

/-! Instantiate the three-dimensional differential symbol directly
from the order-two rest density. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff
open Jet (smooth adjoint partialGrad partialHess evaluate Triple Second)

namespace Potential
open Jet (Spatial firstJet secondJet hessianJet gradientJet)

namespace Coefficients
variable (C : Coefficients) {f : Patch → Site}

theorem smoothD (s : ContDiff ℝ ∞ f) (p : ∀ x, (metric (f x).1).PosDef) (u : Site) :
    smooth (fun y => fderiv ℝ C.energy (f y) u) :=
  contDiff_iff_contDiffAt.mpr fun y =>
    (((C.smoothEnergy (p := f y) (p y)).fderiv_right (m := ∞) (by simp)).comp y
      s.contDiffAt).clm_apply contDiffAt_const

def symbol (s : ContDiff ℝ ∞ f) (p : ∀ x, (metric (f x).1).PosDef) : Symbol where
  L a i x := C.first (f x) (axis a) i
  Q a i j x := C.second (f x) (axis a) i j
  l _ _ := C.smoothD s p _
  q a i j := by
    have h : (fun x => C.second (f x) (axis a) i j) = fun x =>
        fderiv ℝ C.energy (f x)
          (0,0,secondJet (tensor (axis a)) (axis a 6) (hessianJet i j)) :=
      funext fun x => (C.secondDerivative
        ((C.smoothEnergy (p := f x) (p x)).differentiableAt (by simp)) _ _ _).symm
    rw [h]
    exact C.smoothD s p _
  sym a i j := funext fun x => C.secondSym (f x) (axis a) i j

def change (w : X) (η : Patch → ℝ) (x : Patch) : Site :=
  (η x • w,firstJet (tensor w) (w 6) (partialGrad η x),
    secondJet (tensor w) (w 6) (partialHess η x))

theorem differential {y : Site} (d : DifferentiableAt ℝ C.energy y)
    (w : X) (η : Patch → ℝ) (x : Patch) :
    fderiv ℝ C.energy y (change w η x) =
      fderiv ℝ C.energy y (w,0) * η x +
        ∑ i, (C.first y w i * partialGrad η x i +
          ∑ j, C.second y w i j * partialHess η x j i) := by
  have eq : change w η x = η x • ((w,0) : Site) +
      (0,firstJet (tensor w) (w 6) (partialGrad η x),
        secondJet (tensor w) (w 6) (partialHess η x)) := by
    apply Prod.ext <;> simp [change]
  rw [eq,map_add,map_smul,smul_eq_mul,mul_comm (η x)]
  congr 1
  rw [C.spatialDerivative d,Jet.components]
  simp only [Finset.mul_sum,mul_add,first,C.spatialDerivative d,
    Jet.linearJet,second,principalAt,mul_assoc]
  refine Finset.sum_congr rfl fun i _ => congrArg₂ (· + ·) rfl ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← principalComponent _ _ _ _ _ (upperSym y.1) (symmetric w)]
  ring

end Coefficients
end Potential
end Gravity.ClockRecursion
