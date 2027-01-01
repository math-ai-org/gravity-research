module
public import Gravity.ClockVariationForm

/-! Exchange the variation and the time derivative on the tested
Euler covector. This uses symmetry of the actual second differential. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockSpatial
open TorusModes TorusTranslation TorusGenerator TorusGradient TorusRegularPath
open SpatialEnergy (Op)
open TorusWave (Axis)
open ScalarLocalization (Patch)
open Set Filter Topology
open scoped ContDiff
variable {r s : ℕ} {I : Set ℝ} {t : ℝ}
open TorusChain (position)
open TorusSpacetime (Field)
open TorusTail (smoother)
variable {u : ℝ → Phase} {X : Field}
open TorusLegendre (Coefficients chartRegion velocity)
open TorusSymbol (change positionVariation)
open TorusTaylor (hessian)
open TorusConcrete (model)
open TorusDynamical (lift)
open TorusCauchy (Data)
open TorusFromData (Evolution)
open TorusCoefficients (order)
open ClockApprox (RegularSeed)
variable {C : Coefficients} {T : Slab} {B a : ℝ} {D : Data} {n : ℕ}
  {profile : TorusScheme.Profile} [TorusScheme.Coding profile]

open TorusSpacetime (state speed shifted)
open TorusMomentumPath (canonical momentum)
variable {h : 6 ≤ s} {Z : Field}
open TorusParseval (Torus volume48 Component K)
open TorusFrame (Components)
open TorusSpacetime (jet)
open TorusFirstVariation (Family jets form base time space)
open TorusBlocks (put)
open TorusWave (d)
open TorusLocal (integrand)
open TorusTetrad (localFrame)
open TorusEuler (variation)
open ClockADM (chartAt)
open TorusWeakForm (slot)
open TorusContinuous (Fields realize)

theorem mixed {f : ℝ → ℝ → ℝ} (h : ContDiffAt ℝ 2 (Function.uncurry f) (0,t)) :
    HasDerivAt (fun r => deriv (f r) t) (deriv (fun y => deriv (fun r => f r y) 0) t) 0 := by
  let F := Function.uncurry f
  let x : ℝ × ℝ := (0,t)
  let a : ℝ × ℝ := (1,0)
  let b : ℝ × ℝ := (0,1)
  have d := (h.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have n := (h.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)).eventually (by norm_num)
  have l (y : ℝ) : HasDerivAt (fun r => (r,y)) a 0 :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  have k (r : ℝ) : HasDerivAt (fun y => (r,y)) b t :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  have dt : HasDerivAt (fun y => deriv (fun r => f r y) 0)
      (fderiv ℝ (fderiv ℝ F) x b a) t := by
    apply (((ContinuousLinearMap.apply ℝ ℝ a).hasFDerivAt.comp x d.hasFDerivAt).comp_hasDerivAt
      t (k 0)).congr_of_eventuallyEq
    filter_upwards [(k 0).continuousAt.tendsto.eventually n] with y hy
    exact ((hy.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt 0 (l y)).deriv
  rw [dt.deriv,h.isSymmSndFDerivAt (by norm_num) b a]
  apply (((ContinuousLinearMap.apply ℝ ℝ b).hasFDerivAt.comp x d.hasFDerivAt).comp_hasDerivAt
    0 (l t)).congr_of_eventuallyEq
  filter_upwards [(l t).continuousAt.tendsto.eventually n] with r hr
  exact ((hr.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t (k r)).deriv

def read (w : TorusWeakForm.Test) : Family →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ w).comp TorusWeakForm.pair

def tested (B : ℝ) (X : Field) (w : Fields) (t : ℝ) :=
  read (slot none w) (base B X t)

theorem dt (B : ℝ) (a : chartAt X t) (w : Fields) :
    HasDerivAt (tested B X w) (read (slot none w) (time B X t)) t := by
  obtain ⟨J,o,g,v,k⟩ := region a
  exact (read (slot none w)).hasFDerivAt.comp_hasDerivAt (F := Family) (E := ℝ) (𝕜 := ℝ) t
    (TorusFirstVariation.dt B (TorusFirstVariation.formSmooth B o v k g))

theorem testValue (hs : 3 ≤ s) (B : ℝ) (a : chartAt X t) (w : H) :
    variation B hs X t (0,lower 1 w) = tested B X (position hs w) t := by
  obtain ⟨J,o,g,v,k⟩ := region a
  rw [TorusWeakForm.variation hs B k g,TorusWeakForm.timeTest]
  rfl

theorem Variation.mixed (p : Variation B h I X u) (ht : t ∈ I) (w : Fields) :
    HasDerivAt (fun r => read (slot none w) (time B (vary h X u r) t))
      (deriv (fun y => deriv (fun r => tested B (vary h X u r) w y) 0) t) 0 := by
  let f := fun r => tested B (vary h X u r) w
  have a : ContDiffAt ℝ 2 (Function.uncurry f) (0,t) := by
    have k := joint B p.opens p.spacetime p.chart (smoothField (order h) p.opens p.smooth) ht
    have c : ContDiffAt ℝ 2 (fun x : ℝ × ℝ => (x.1,x.2,(0:Patch))) (0,t) := by fun_prop
    exact (read (slot none w)).contDiff.contDiffAt.comp (0,t)
      ((k.of_le (by simp)).comp (0,t) c)
  apply (ClockSpatial.mixed a).congr_of_eventuallyEq
  exact (p.charts ht).mono fun _ e => (dt B e w).deriv.symm

end Gravity.ClockSpatial
