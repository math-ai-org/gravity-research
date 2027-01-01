module
public import Gravity.ClockSpacetimeVolume

/-! The two spatial derivatives of each shift component commute.
Dividing its first derivative by the lapse adds the acceleration. -/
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

omit hx r in
include a in
theorem shiftComponent (k : I) :
    smooth (fun y => Z.shift t y k) :=
  (EuclideanSpace.proj k : Patch →L[ℝ] ℝ).contDiff.comp a.shift

omit r in
include a in
theorem shiftRule (i j k : I) :
    partialD i (fun y => Z.shear t y k j) x + Z.tilt t i x * Z.shear t x k j =
      partialD j (fun y => Z.shear t y k i) x + Z.tilt t j x * Z.shear t x k i := by
  let F := fun y => Z.shift t y k
  have u := (a.positive x hx).ne'
  have v (l) := ((GraphLog.entry k l).hasFDerivAt.comp x
    ((a.shearRegular hx).differentiableAt (by simp)).hasFDerivAt).differentiableAt
  have p (i j) : partialD i (partialD j F) x =
      Z.lapse t x * (partialD i (fun y => Z.shear t y k j) x + Z.tilt t i x * Z.shear t x k j) := by
    have e : partialD j F =ᶠ[𝓝 x] fun y => Z.lapse t y * Z.shear t y k j := by
      filter_upwards [a.lapse.continuous.continuousAt.eventually_ne u] with y hy
      change partialD j F y = _ * (partialD j F y / Z.lapse t y)
      field_simp
    have s : DifferentiableAt ℝ (fun y => Z.shear t y k j) x := v j
    rw [show partialD i (partialD j F) x = partialD i (fun y => Z.lapse t y * Z.shear t y k j) x
        from congrArg (fun L : Patch →L[ℝ] ℝ => L (dir i)) e.fderiv_eq,
      productAt (a.lapse.differentiable (by simp) x) s,tilt]
    field_simp
  apply mul_left_cancel₀ u
  rw [← p,← p]
  exact Jet.commute (a.shiftComponent k) j i x

include m
theorem shapeD (i k j : I) :
    partialD i (fun y => Z.shapeAt π H (t,y) k j) x =
      (Z.observer π H t x).slope i k j := by
  have c : DifferentiableAt ℝ (fun y : Patch => (t,y)) x := by fun_prop
  have d := ((r.self_of_nhds.shapeRegular hx m).differentiableAt (by simp)).comp x c
  exact congrArg (fun L : Patch →L[ℝ] ℝ => L (dir i))
    ((GraphLog.entry k j).hasFDerivAt.comp x d.hasFDerivAt).fderiv

theorem shapeDiff (i j : I) :
    DifferentiableAt ℝ (fun y => Z.shapeAt π H (t,y) i j) x := by
  have c : DifferentiableAt ℝ (fun y : Patch => (t,y)) x := by fun_prop
  have d := ((r.self_of_nhds.shapeRegular hx m).differentiableAt (by simp)).comp x c
  exact ((GraphLog.entry i j).hasFDerivAt.comp x d.hasFDerivAt).differentiableAt

omit m in
theorem shiftDiff (i j : I) :
    DifferentiableAt ℝ (fun y => Z.shear t y i j) x :=
  ((GraphLog.entry i j).hasFDerivAt.comp x
    ((r.self_of_nhds.shearRegular hx).differentiableAt (by simp)).hasFDerivAt).differentiableAt

end Solution
end History
end Gravity.ClockRecursion.Space
