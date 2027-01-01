module
public import Gravity.ClockEulerTesting

/-! All Fourier probes times constant component vectors are admissible
position tests. Vanishing on that set determines the pointwise residual. -/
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
open TorusCoefficients (average)
open TorusComposition (applyField)
open ClockProbe (probe)
open ClockSource (mode)
open MeasureTheory

def localBalance (A : Family) (D : Axis → Family) (E : Family) (z : Torus) (v : Components) :=
  E z (put none v) + ∑ i, D i z (put (d i) v) - A z (put (some none) v)

theorem averageBalance (A : Family) (D : Axis → Family) (E : Family) (w : Fields) :
    functional A D E w = ∫ z, localBalance A D E z (w z) ∂volume48 := by
  let l := applyField E (slot none w) + (∑ i, applyField (D i) (slot (d i) w)) -
    applyField A (slot (some none) w)
  have e : average l = functional A D E w := by
    unfold l
    rw [map_sub,map_add,map_sum]
    rfl
  rw [← e]
  apply integral_congr_ae
  filter_upwards with z
  simp only [l,sub_apply,add_apply,sum_apply]
  rfl

theorem separate (hs : 3 ≤ s) (A : Family) (D : Axis → Family) (E : Family)
    (zero : ∀ w, functional A D E (position hs w) = 0) (z : Torus) (v : Components) :
    localBalance A D E z v = 0 := by
  have cont : Continuous (fun y => localBalance A D E y v) := by
    unfold localBalance
    fun_prop
  apply ClockProbe.separate cont _ z
  intro k
  have e := zero (state s (fun _ => probeField k v) 0)
  rw [TorusSpacetime.original hs (probeSmooth k v) (mem_univ _),averageBalance] at e
  refine Eq.trans (integral_congr_ae ?_) e
  filter_upwards with y
  change probe k y * localBalance A D E y v = localBalance A D E y (probe k y • v)
  simp only [localBalance,map_smul,smul_eq_mul,mul_sub,mul_add,Finset.mul_sum]
end Gravity.ClockSpatial
