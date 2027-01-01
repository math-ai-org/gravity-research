module
public import Gravity.ClockPotentialModel
public import Gravity.ClockPotentialMetric

/-! Coordinate geometry at a point of the field chart. Only the
undifferentiated fields and their actual first derivatives are used. -/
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

def raisedGrad (p : Site) (k : I) := ∑ j, upper p.1 k j * p.2.1.2 j

structure At (f : Patch → Site) (g : Geometry) (x : Patch) : Prop where
  smooth : ContDiff ℝ ∞ f
  pos : (metric (f x).1).PosDef
  G : ∀ i j k, partialD i (fun y => tensor (f y).1 j k) x = (f x).2.1.1 i j k
  φ : ∀ i, partialD i (fun y => (f y).1 6) x = (f x).2.1.2 i
  slope : g.u x = raisedGrad (f x)
  connection : g.Γ x = Jet.christ (upper (f x).1) (f x).2.1.1

namespace At
variable (a : At f g x)
include a

theorem symmetricG (i : I) : sym ((f x).2.1.1 i) := by
  intro j k
  rw [← a.G,← a.G]
  simp only [tensor,swap j k]

theorem symmetricΓ (k : I) : sym (g.Γ x k) := by
  intro i j
  rw [a.connection,Jet.christ,Jet.christ]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Jet.lower,Jet.lower,a.symmetricG d i j,add_comm]

def spatial (f : Patch → Site) (y : Patch) : Mat := metric (f y).1

theorem smoothSpatial : ContDiff ℝ ∞ (spatial f) := smoothMetric.comp a.smooth.fst

theorem metricD (i j k : I) :
    fderiv ℝ (spatial f) x (dir i) j k = 2 * (f x).2.1.1 i j k := by
  have h := (GraphLog.entry j k).hasFDerivAt.comp x
    (a.smoothSpatial.differentiable (by simp) x).hasFDerivAt
  have d : DifferentiableAt ℝ (fun y => tensor (f y).1 j k) x :=
    (contDiff_pi.mp a.smooth.fst (slot j k)).differentiable (by simp) x
  have t := h.unique (d.hasFDerivAt.const_mul 2)
  rw [← a.G,partialD]
  exact congrArg (fun F : Patch →L[ℝ] ℝ => F (dir i)) t

theorem inverseD (i j k : I) :
    partialD i (fun y => upper (f y).1 j k) x =
      Jet.inverseD (upper (f x).1) (f x).2.1.1 i j k := by
  have d := ((GraphRank.smoothInv a.pos.isUnit).differentiableAt (by simp)).hasFDerivAt.comp x
    (a.smoothSpatial.differentiable (by simp) x).hasFDerivAt
  have e := (GraphLog.entry j k).hasFDerivAt.comp x d
  have eq : partialD i (fun y => upper (f y).1 j k) x =
      (fderiv ℝ (fun M : Mat => M⁻¹) (metric (f x).1) (fderiv ℝ (spatial f) x (dir i))) j k :=
    congrArg (fun F : Patch →L[ℝ] ℝ => F (dir i)) e.fderiv
  rw [eq,inverseDerivative (isUnit_iff_ne_zero.mpr a.pos.det_pos.ne')]
  simp only [Matrix.neg_apply,Matrix.mul_apply,Finset.sum_mul,a.metricD,Jet.inverseD,upper]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end At
end Potential
end Gravity.ClockRecursion
