module
public import Gravity.ClockEulerSeparation

/-! The derivative of the Euler residual vanishes at every event. -/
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
open TorusFirstVariation (evaluate)
open TorusFirstVariation (formSmooth localForm dt dx atZero value)
open TorusGraph (Slot)
open TorusPartial (Event)

def euler (B : ℝ) (X : Field) (p : Event) (v : Components) :=
  deriv (fun r => localForm B X r p.2 (put none v)) p.1 +
    (∑ i : Axis, deriv (fun r : ℝ =>
      localForm B X p.1 (p.2 + TorusShift.displacement (r • axis i)) (put (d i) v)) 0) -
  localForm B X p.1 p.2 (put (some none) v)

theorem atEvent (B : ℝ) (a : chartAt X t) (z : Torus) (v : Components) :
    euler B X (t,z) v = localBalance (base B X t) (space B X t) (time B X t) z v := by
  obtain ⟨J,hI,ht,h,g⟩ := region a
  have a := formSmooth B hI h g ht
  have b : HasDerivAt (fun r => localForm B X r z (put none v))
      (time B X t z (put none v)) t := by
    have u := (evaluate z (put none v)).hasFDerivAt.comp_hasDerivAt (F := Family) (E := ℝ) (𝕜 := ℝ) t (TorusFirstVariation.dt B a)
    apply u.congr_of_eventuallyEq
    filter_upwards [hI.mem_nhds ht] with r hr
    rw [← atZero B g hr]
    rfl
  have c (i : Axis) : HasDerivAt (fun r : ℝ =>
      localForm B X t (z + TorusShift.displacement (r • axis i)) (put (d i) v))
      (space B X t i z (put (d i) v)) 0 := by
    have u := (evaluate z (put (d i) v)).hasFDerivAt.comp_hasDerivAt (F := Family) (E := ℝ) (𝕜 := ℝ) 0 (dx B a i)
    apply u.congr_of_eventuallyEq
    filter_upwards with r
    rw [← value B g ht]
    rfl
  simp only [euler,b.deriv,fun i => (c i).deriv,atZero B g ht,localBalance]

def combine (R : Slot → Family →L[ℝ] ℝ) (A : Family) (D : Axis → Family) (E : Family) :=
  R none E + ∑ i, R (d i) (D i) - R (some none) A

theorem combineDeriv (R : Slot → Family →L[ℝ] ℝ)
    {A E : ℝ → Family} {D : ℝ → Axis → Family}
    (a : ContDiffAt ℝ ∞ A 0) (e : ContDiffAt ℝ ∞ E 0)
    (b : ∀ i, ContDiffAt ℝ ∞ (fun r => D r i) 0) :
    HasDerivAt (fun r => combine R (A r) (D r) (E r))
      (combine R (deriv A 0) (fun i => deriv (fun r => D r i) 0) (deriv E 0)) 0 := by
  have m {f : ℝ → Family} (g : ContDiffAt ℝ ∞ f 0) (i : Slot) :
      HasDerivAt (fun r => R i (f r)) (R i (deriv f 0)) 0 :=
    (R i).hasFDerivAt.comp_hasDerivAt (F := Family) (E := ℝ) (𝕜 := ℝ) 0
      (g.differentiableAt (by simp)).hasDerivAt
  exact ((m e none).add (HasDerivAt.fun_sum fun i _ => m (b i) (d i))).sub (m a (some none))

theorem Variation.pointwise (p : Variation B h I X u) (nz : B ≠ 0) (ht : t ∈ I)
    (z : Torus) (v : Components) :
    HasDerivAt (fun r => euler B (vary h X u r) (t,z) v) 0 0 := by
  let A := fun r => base B (vary h X u r) t
  let D := fun r => space B (vary h X u r) t
  let E := fun r => time B (vary h X u r) t
  obtain ⟨a,e,b⟩ := p.forms ht
  have m (R) := combineDeriv (A := A) (D := D) (E := E) R a e b
  have k : localBalance (deriv A 0) (fun i => deriv (fun r => D r i) 0)
      (deriv E 0) z v = 0 := by
    apply separate (order h)
    intro w
    exact (m (fun i => read (slot i (TorusChain.position (order h) w)))).unique (p.integrated nz ht w)
  nth_rw 1 [← k]
  apply (m (fun i => evaluate z (put i v))).congr_of_eventuallyEq
  exact (p.charts ht).mono fun _ c => atEvent B c z v

end Gravity.ClockSpatial
