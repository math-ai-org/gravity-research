module
public import Gravity.ClockSpacetimeSpatial

/-! Normal derivatives of the measured velocity give the remaining
tidal components and the second scalar derivative. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion.Space
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff Matrix Matrix.Norms.Operator
open Potential
open Jet (smooth Triple Quad)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {π : E →L[ℝ] Site} {J : Prolongation E} {F : Potential.Normal.Polynomial}
  {H : E → X → ℝ} {Ω : Set E} {W : Set (E × X)}
  {O : Set Patch} {t : ℝ} {x : Patch}

namespace History
variable {Z : History E} (a : Z.Solution π J H W O t) (hx : x ∈ O)

open Gravity.ClockRecursion.Potential.Normal (Γ)
variable (r : ∀ᶠ u in 𝓝 t, Z.Solution π J H W O u)
variable (m : Model π F H Ω W)
namespace Solution
include hx r

include m
theorem tidalSlot (i j : I) :
    Z.riemann π none (some j) (some i) none (t,x) = (Z.observer π H t x).tidal i j := by
  have b := transfer hx r none (some j) (some i) none
    (L := fun y => Z.vel H y (slot j i)) (fun u y _ _ => (Z.observer π H u y).extrinsic j i)
  have l := transfer hx r (some j) none (some i) none
    (L := fun y => Z.tilt y.1 i y.2) (fun u y _ _ => (Z.observer π H u y).lapse i)
  have e := ((ContinuousLinearMap.proj (slot j i) : X →L[ℝ] ℝ).hasFDerivAt.comp (t,x)
    ((r.self_of_nhds.velocity hx m).differentiableAt (by simp)).hasFDerivAt).fderiv
  have d : Z.diff none (fun y => Z.vel H y (slot j i)) (t,x) =
      curvature (Z.observer π H t x).bend j i :=
    congrArg (fun L : Event →L[ℝ] ℝ => L (Z.normal t x)) e
  rw [r.self_of_nhds.component hx,b,l,d]
  rfl

theorem secondTime :
    Z.diff none (Z.diff none (Z.scalarAt π)) (t,x) = (Z.observer π H t x).bend 6 := by
  rw [scalarTransfer hx r none none (L := fun y => Z.vel H y 6) (fun _ _ => rfl)]
  exact congrArg (fun L : Event →L[ℝ] ℝ => L (Z.normal t x))
    (Observer.scalarMap.hasFDerivAt.comp (t,x)
      ((r.self_of_nhds.velocity hx m).differentiableAt (by simp)).hasFDerivAt).fderiv

omit m in
theorem secondSpace (j i : I) :
    Z.diff (some j) (Z.diff (some i) (Z.scalarAt π)) (t,x) =
      (Z.site π (t,x)).2.2.2 j i := by
  have v := r.self_of_nhds
  rw [scalarTransfer hx r (some j) (some i) (L := fun y => (Z.site π y).2.1.2 i)
    (fun _ _ => rfl)]
  have u : (fun y => (Z.site π (t,y)).2.1.2 i) =ᶠ[𝓝 x]
      fun y => (Space.fields π (Z.state t).data y).2.1.2 i := by
    filter_upwards [v.openPatch.mem_nhds hx] with y hy
    rw [v.contact y hy]
  have e := Honest.ds (f := Space.fields π (Z.state t).data)
    (honest π ((Z.state t).chart.smooth 0)) j i x
  rw [v.contact x hx] at e
  exact (congrArg (fun L : Patch →L[ℝ] ℝ => L (dir j)) u.fderiv_eq).trans e

theorem box : Z.contract π (Z.second π) (t,x) = (Z.observer π H t x).wave := by
  have v := r.self_of_nhds
  simp only [contract,Fintype.sum_option,inverseEq Z π H,Observer.inv4,zero_mul,Finset.sum_const_zero,
    zero_add,add_zero,second,v.connect hx,v.gradient hx,secondTime hx r m,secondSpace hx r,
    neg_one_mul,Observer.wave]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have eq : (Z.observer π H t x).A j i = (Z.observer π H t x).A i j := upperSym _ j i
  rw [eq]
  rfl

end Solution
end History
end Gravity.ClockRecursion.Space
