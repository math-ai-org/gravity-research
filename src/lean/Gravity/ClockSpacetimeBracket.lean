module
public import Gravity.ClockSpacetimeRicci

/-! The frame commutator is fixed by the derivatives of the lapse
and shift. No displacement law enters this calculation. -/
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
theorem splitSpatial (v : Patch) : ((0:ℝ),v) = ∑ i, v i • ((0:ℝ),dir i) := by
  rw [Fin.sum_univ_three]
  ext j
  · simp
  fin_cases j <;> simp [dir]

omit hx in
theorem shiftD (i j : I) (x : Patch) :
    step i (Z.shift t) x j = partialD i (fun y => Z.shift t y j) x := by
  have d := ((EuclideanSpace.proj j : Patch →L[ℝ] ℝ).hasFDerivAt.comp x
    (r.self_of_nhds.shift.differentiable (by simp) x).hasFDerivAt).fderiv
  exact (congrArg (fun L : Patch →L[ℝ] ℝ => L (dir i)) d).symm

theorem frameD (i : I) :
    HasDerivAt (fun u : ℝ => Z.normal t (x+u • dir i))
      (-(Z.tilt t i x • Z.normal t x + ∑ k, Z.shear t x k i • ((0:ℝ),dir k))) 0 := by
  have v := r.self_of_nhds
  have u := (v.positive x hx).ne'
  have h := (along (v.lapse.differentiable (by simp) x) i).inv (by simpa using u)
  have l := (hasDerivAt_const (x := (0:ℝ)) (c := (1:ℝ))).prodMk
    (spatialD (v.shift.differentiable (by simp) x) i).neg
  have p := h.smul l
  simp only [Pi.inv_apply,Pi.neg_apply,zero_smul,add_zero] at p
  convert p using 1
  · rfl
  have c : (∑ k, Z.shear t x k i • ((0:ℝ),dir k)) =
      (Z.lapse t x)⁻¹ • ((0:ℝ),step i (Z.shift t) x) := by
    rw [splitSpatial,Finset.smul_sum]
    simp only [shear,Matrix.of_apply,smul_smul,shiftD r i,div_eq_mul_inv,mul_comm _ (Z.lapse t x)⁻¹]
  have e : ((0:ℝ),-step i (Z.shift t) x) = -((0:ℝ),step i (Z.shift t) x) := by simp
  rw [c,e,smul_neg,normal,smul_smul,neg_add,← neg_smul,add_comm]
  have l' : -(Z.tilt t i x * (Z.lapse t x)⁻¹) =
      -partialD i (Z.lapse t) x / Z.lapse t x ^ 2 := by unfold tilt;field_simp
  rw [l']

end Solution
end History
end Gravity.ClockRecursion.Space
