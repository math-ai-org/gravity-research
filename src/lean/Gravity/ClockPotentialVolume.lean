module
public import Gravity.ClockPotentialGeometry

/-! The contracted connection cancels the divergence of the densitized
inverse metric. This is a consequence of the coordinate derivatives. -/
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

set_option maxHeartbeats 1400000 in
theorem compatibility (A : Matrix3) (G : Triple) (s : sym A) (h : ∀ j, sym (G j)) (k : I) :
    (∑ j, (tr A (G j) * A k j + Jet.inverseD A G j k j)) +
      (∑ i, ∑ j, A i j * Jet.christ A G k i j) = 0 := by
  have m (p q) := s p q
  have n (a p q) := h a p q
  simp only [tr,Jet.inverseD,Jet.christ,Jet.lower,Fin.sum_univ_three,m,n]
  ring

namespace At
variable (a : At f g x)
include a

theorem radiusD (i : I) : partialD i (fun y => volumeAt (f y).1) x =
    volumeAt (f x).1 * tr (upper (f x).1) ((f x).2.1.1 i) := by
  have d : DifferentiableAt ℝ root (spatial f x) := by
    exact ((ClockLocal.det.contDiffAt.sqrt a.pos.det_pos.ne').differentiableAt (by simp))
  have e := d.hasFDerivAt.comp x (a.smoothSpatial.differentiable (by simp) x).hasFDerivAt
  have eq : partialD i (fun y => volumeAt (f y).1) x =
      fderiv ℝ root (metric (f x).1) (fderiv ℝ (spatial f) x (dir i)) :=
    congrArg (fun F : Patch →L[ℝ] ℝ => F (dir i)) e.fderiv
  rw [eq,volumeDerivative a.pos]
  have h (p q) := a.symmetricG i p q
  simp only [tr,root,volumeAt,upper,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,
    a.metricD,Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [h k j]
  ring

theorem radiusDiff : DifferentiableAt ℝ (fun y => volumeAt (f y).1) x :=
  ((smoothVolume a.pos).comp (f := fun y => (f y).1) x a.smooth.fst.contDiffAt).differentiableAt
    (by simp)

theorem upperDiff (i j : I) : DifferentiableAt ℝ (fun y => upper (f y).1 i j) x :=
  (contDiffAt_pi.mp (contDiffAt_pi.mp ((smoothUpper a.pos).comp
    (f := fun y => (f y).1) x a.smooth.fst.contDiffAt) i) j).differentiableAt (by simp)

end At
end Potential
end Gravity.ClockRecursion
