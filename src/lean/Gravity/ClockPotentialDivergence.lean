module
public import Gravity.ClockPotentialVolume
public import Gravity.ClockPotentialScalar

/-! Divergence of the scalar principal symbol with variable e. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff
open Jet (smooth adjoint partialGrad partialHess evaluate Triple Second)

namespace Potential
open Jet (Spatial firstJet secondJet hessianJet gradientJet)
open scoped Matrix.Norms.Operator
variable {f : Patch → Site} {g : Geometry} {x : Patch}

theorem productAt {N M : Patch → ℝ} (n : DifferentiableAt ℝ N x) (m : DifferentiableAt ℝ M x)
    (i : I) : partialD i (fun y => N y * M y) x =
      N x * partialD i M x + M x * partialD i N x := by
  rw [partialD,(n.hasFDerivAt.fun_mul m.hasFDerivAt).fderiv]
  simp [partialD]

namespace At
variable (a : At f g x)
include a

theorem scalarDiff : DifferentiableAt ℝ (fun y => (f y).1 6) x :=
  (contDiff_pi.mp a.smooth.fst 6).differentiable (by simp) x

theorem chain (E : ℝ → ℝ) (s : ContDiff ℝ ∞ E) (i : I) :
    partialD i (fun y => E ((f y).1 6)) x = deriv E ((f x).1 6) * (f x).2.1.2 i := by
  have h := (s.differentiable (by simp) ((f x).1 6)).hasDerivAt.comp_hasFDerivAt
    x a.scalarDiff.hasFDerivAt
  simp only [Function.comp_def] at h
  rw [partialD,h.fderiv,← a.φ]
  simp [partialD]

theorem scalarRate (C : Coefficients) (k j : I) :
    partialD j (fun y => C.second (f y) (axis 6) k j) x =
      volumeAt (f x).1 * (C.e ((f x).1 6) *
        (tr (upper (f x).1) ((f x).2.1.1 j) * upper (f x).1 k j +
          Jet.inverseD (upper (f x).1) (f x).2.1.1 j k j) +
        deriv C.e ((f x).1 6) * (upper (f x).1 k j * (f x).2.1.2 j)) := by
  have t : DifferentiableAt ℝ (fun y => C.e ((f y).1 6)) x :=
    (C.laplace.differentiable (by simp) _).comp x a.scalarDiff
  simp_rw [C.secondScalar]
  rw [productAt a.radiusDiff (t.fun_mul (a.upperDiff k j)),productAt t (a.upperDiff k j),
    a.chain _ C.laplace,a.inverseD,a.radiusD]
  ring

theorem scalarDiv (C : Coefficients) (k : I) :
    (∑ j, partialD j (fun y => C.second (f y) (axis 6) k j) x) =
      volumeAt (f x).1 * (deriv C.e ((f x).1 6) * raisedGrad (f x) k -
        C.e ((f x).1 6) * Coefficients.contraction (f x) k) := by
  have h := eq_neg_of_add_eq_zero_left (compatibility _ _ (upperSym (f x).1) a.symmetricG k)
  simp only [a.scalarRate,← Finset.mul_sum,Finset.sum_add_distrib]
  unfold Coefficients.contraction raisedGrad
  simp only [Finset.sum_add_distrib] at h
  rw [h]
  ring

end At
end Potential
end Gravity.ClockRecursion
