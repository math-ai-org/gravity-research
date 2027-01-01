module
public import Gravity.ClockPointwiseVariation

/-! Moving tests for the linearized Euler equation. The zero-order
Euler equation is needed only at the unperturbed field. -/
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
variable {p : Event}

theorem expansion (a : chartAt X p.1) (B : ℝ) (v : Components) :
    euler B X p v = ∑ i : Component, v i * euler B X p (Pi.single i 1) := by
  let l : Components →L[ℝ] ℝ :=
    (time B X p.1 p.2).comp (put none) +
    (∑ i, (space B X p.1 i p.2).comp (put (d i))) -
    (base B X p.1 p.2).comp (put (some none))
  have f (w : Components) : euler B X p w = l w := by
    rw [show p = (p.1,p.2) from rfl,atEvent B a]
    simp only [l,sub_apply,add_apply,sum_apply,ContinuousLinearMap.comp_apply,localBalance]
  have q : ∑ i : Component, v i • (Pi.single i 1 : Components) = v := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  simp only [f,← smul_eq_mul,← map_smul,← map_sum,q]

theorem Variation.moving (m : Variation B h I X u) (nz : B ≠ 0)
    (ht : p.1 ∈ I) (e : TorusFirstVariation.equation B X p.1)
    {v : ℝ → Components} (d : DifferentiableAt ℝ v 0) :
    HasDerivAt (fun r => euler B (vary h X u r) p (v r)) 0 0 := by
  have z (w : Components) : euler B (vary h X u 0) p w = 0 := by
    rw [vary,origin]
    exact sub_eq_zero.mpr (e _ _)
  have f (i : Component) :
      HasDerivAt (fun r => v r i * euler B (vary h X u r) p (Pi.single i 1)) 0 0 := by
    simpa only [z,mul_zero,add_zero] using
      ((differentiableAt_pi.mp d i).hasDerivAt.fun_mul
        (m.pointwise nz ht p.2 (Pi.single i 1)))
  have l := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => f i
  rw [Finset.sum_const_zero] at l
  apply l.congr_of_eventuallyEq
  exact (m.charts ht).mono fun _ c => expansion (p := p) c B _

end Gravity.ClockSpatial
