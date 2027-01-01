module
public import Gravity.ClockEinsteinHistory

/-! Actual derivatives along the normal and along the coordinate
lines of a slice. The acceleration is the spatial log-lapse gradient. -/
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

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
theorem lineD (Z : History E) {F : Event → V} (d : DifferentiableAt ℝ F (t,x)) :
    HasDerivAt (F ∘ Z.line t x) (Z.rate F t x) 0 := by
  have e : HasDerivAt (Z.line t x) (Z.normal t x) 0 := by
    simpa only [one_smul] using!
      ((hasDerivAt_id' (0:ℝ)).smul_const (Z.normal t x)).const_add (t,x)
  exact d.hasFDerivAt.comp_hasDerivAt_of_eq 0 e (by simp [line])

theorem spatialD {F : Patch → V} (d : DifferentiableAt ℝ F x) (i : I) :
    HasDerivAt (fun r : ℝ => F (x+r • dir i)) (step i F x) 0 := by
  have e : HasDerivAt (fun r : ℝ => x+r • dir i) (dir i) 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const (dir i)).const_add x
  exact d.hasFDerivAt.comp_hasDerivAt_of_eq 0 e (by simp)

include a hx
theorem Solution.lapseData :
    Observer.Lapse (Z.observer π H t x) (Z.lapse t) x := by
  have u := a.positive x hx
  have r (i) : partialD i (Z.lapse t) x = Z.lapse t x * Z.tilt t i x :=
    by unfold tilt; field_simp
  refine ⟨u,r,fun i j => ?_⟩
  have f := (Jet.pd a.lapse i).differentiable (by simp) x
  have g := a.lapse.differentiable (by simp) x
  have d : DifferentiableAt ℝ (Z.tilt t i) x := by
    unfold tilt
    simp only [div_eq_mul_inv]
    exact f.fun_mul (g.inv u.ne')
  have e := ((along g j).fun_mul (along d j))
  have q : partialD j (partialD i (Z.lapse t)) x =
      partialD j (Z.lapse t) x * Z.tilt t i x + Z.lapse t x * partialD j (Z.tilt t i) x := by
    apply (along f j).unique
    simp only [zero_smul,add_zero] at e
    apply e.congr_of_eventuallyEq
    filter_upwards [(along g j).continuousAt.eventually_ne (by simpa using u.ne')] with s hs
    unfold tilt
    field_simp
  change _ = Z.lapse t x * (partialD j (Z.tilt t i) x + Z.tilt t j x * Z.tilt t i x)
  rw [q,r j]
  ring

end History
end Gravity.ClockRecursion.Space
