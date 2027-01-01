module
public import Gravity.ClockSpacetimeBracket

/-! Commuting the normal and spatial derivatives of a scalar. The
extra terms are the frame brackets, even for a varying lapse. -/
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
theorem restrictD {F : Event → ℝ} (d : DifferentiableAt ℝ F (t,x)) (i : I) :
    partialD i (fun y => F (t,y)) x = fderiv ℝ F (t,x) (0,dir i) := by
  have b := (hasFDerivAt_const (𝕜 := ℝ) (c := t) (x := x)).prodMk (hasFDerivAt_id (𝕜 := ℝ) x)
  exact congrArg (fun L : Patch →L[ℝ] ℝ => L (dir i)) (d.hasFDerivAt.comp x b).fderiv

omit hx r in
theorem normalDerivative (Z : History E) {F : Event → ℝ} (c : ContDiffAt ℝ ∞ F (t,x)) (i : I) :
    Z.rate (fun y => fderiv ℝ F y (0,dir i)) t x =
      fderiv ℝ (fderiv ℝ F) (t,x) (0,dir i) (Z.normal t x) := by
  have u := (c.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  unfold rate
  rw [(u.hasFDerivAt.clm_apply (hasFDerivAt_const _ _)).fderiv]
  simpa using (c.isSymmSndFDerivAt (by simp)).eq (Z.normal t x) (0,dir i)

theorem commuteFrame {F : Event → ℝ} (c : ContDiffAt ℝ ∞ F (t,x)) (i : I) :
    HasDerivAt (fun u : ℝ => Z.rate F t (x+u • dir i))
      (Z.rate (fun y => fderiv ℝ F y (0,dir i)) t x -
        (Z.tilt t i x * Z.rate F t x +
          ∑ k, Z.shear t x k i * partialD k (fun y => F (t,y)) x)) 0 := by
  have l : HasDerivAt (fun u : ℝ => (t,x+u • dir i)) (0,dir i) 0 := by
    simpa only [one_smul] using! (hasDerivAt_const (x := (0:ℝ)) (c := t)).prodMk
      (((hasDerivAt_id' (0:ℝ)).smul_const (dir i)).const_add x)
  have k := (c.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have e := (k.hasFDerivAt.comp_hasDerivAt_of_eq 0 l (by simp)).clm_apply (frameD hx r i)
  rw [normalDerivative Z c i]
  simp only [restrictD (c.differentiableAt (by simp))]
  simp only [zero_smul,add_zero,Function.comp_apply,map_neg,map_add,map_sum,map_smul,
    smul_eq_mul,← sub_eq_add_neg] at e
  exact e

end Solution
end History
end Gravity.ClockRecursion.Space
