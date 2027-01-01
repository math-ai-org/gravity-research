module
public import Gravity.ClockLegendreDual
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! Smooth dependence of the inverse on the finite spatial jet. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion
open ClockKinetic Filter Topology Set
open scoped ContDiff
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  {H : B → X → ℝ} {z : B}

def velocityMap (H : B → X → ℝ) (a : B × X) := (a.1,momentum (H a.1) a.2)

def recoverMap (H : B → X → ℝ) (a : B × X) := (a.1,inverse (H a.1) a.2)

structure Regular (H : B → X → ℝ) (z : B) : Prop where
  smooth : ContDiffAt ℝ ∞ (Function.uncurry H) (z,0)
  analytic : AnalyticAt ℝ (H z) 0
  even : ∀ᶠ x in 𝓝 (0:X), H z (-x) = H z x
  hessian : Function.Injective (fderiv ℝ (fderiv ℝ (H z)) 0)

omit [FiniteDimensional ℝ B] in
theorem velocityRegular {x : B × X} (a : ContDiffAt ℝ ∞ (Function.uncurry H) x) :
    ContDiffAt ℝ ∞ (velocityMap H) x := by
  have eq : velocityMap H =ᶠ[𝓝 x] fun p : B × X =>
      (p.1,coordinates (fderiv ℝ (Function.uncurry H) p ∘L ContinuousLinearMap.inr ℝ B X)) := by
    filter_upwards [(a.of_le (show 1 ≤ ∞ by simp)).eventually (by simp)] with p hp
    have k := (hp.differentiableAt one_ne_zero).hasFDerivAt.comp (f := fun y : X => (p.1,y)) p.2
      ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id (𝕜 := ℝ) p.2))
    exact Prod.ext rfl (congrArg coordinates k.fderiv)
  apply ContDiffAt.congr_of_eventuallyEq _ eq
  exact contDiffAt_fst.prodMk (coordinates.contDiff.contDiffAt.comp _
    ((a.fderiv_right (m := ∞) (by simp)).clm_comp contDiffAt_const))

omit [FiniteDimensional ℝ B] in
theorem smoothVelocity (a : Regular H z) : ContDiffAt ℝ ∞ (velocityMap H) (z,0) :=
  velocityRegular a.smooth

theorem velocityInvertible (a : Regular H z) :
    ∃ D : (B × X) ≃L[ℝ] (B × X),
      HasFDerivAt (velocityMap H) D.toContinuousLinearMap (z,0) := by
  let D := fderiv ℝ (velocityMap H) (z,0)
  have d := ((smoothVelocity a).differentiableAt (by simp)).hasFDerivAt
  have first (x : B × X) : (D x).1 = x.1 :=
    congrArg (fun f : (B × X) →L[ℝ] B => f x)
      (d.fst.unique (hasFDerivAt_fst (𝕜 := ℝ) (p := (z,(0:X)))))
  obtain ⟨A,eq⟩ := invertibleGradient a.analytic a.hessian
  have second (y : X) : (D (0,y)).2 = A y := by
    have t := d.snd.comp (f := fun x : X => (z,x)) 0
      ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id (𝕜 := ℝ) (0:X)))
    have k := t.unique (analyticGradient a.analytic).differentiableAt.hasFDerivAt
    rw [eq] at k
    exact congrArg (fun f : X →L[ℝ] X => f y) k
  have inj : Function.Injective D := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨x,y⟩ h
    have hx : x = 0 := (first (x,y)).symm.trans (congrArg Prod.fst h)
    subst x
    have hy : A y = 0 := (second y).symm.trans (congrArg Prod.snd h)
    simp [A.map_eq_zero_iff.mp hy]
  have sur : Function.Surjective D.toLinearMap := LinearMap.injective_iff_surjective.mp inj
  exact ⟨ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr inj)
    (LinearMap.range_eq_top.mpr sur),d⟩

end Gravity.ClockRecursion
