module
public import Gravity.ClockUniformGauge

/-! Linearized metric and scalar equations for the reconstructed
phase variation. No equation is assumed for nonzero parameters. -/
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
open TorusCoordinateField (J G)
open TorusJetDensity (good)
open TorusCauchyLimit (coupling)
open HarmonicJets (Index)
open ClockResidual (testAt)
open TorusMetricFlux (test)
variable {κ g : ℝ} {p : Event}

theorem Variation.jets (m : Variation B h I X u) (t : p.1 ∈ I) :
    ClockJoint.Joint (fun r => J (vary h X u r)) p :=
  ClockJoint.jet m.opens m.spacetime (smoothField (order h) m.opens m.smooth) t

theorem Variation.metric (m : Variation B h I X u) (nz : B ≠ 0) (cal : 2*B*κ = 1)
    (t : p.1 ∈ I) (e : TorusFirstVariation.equation B X p.1) (i j : Index) :
    HasDerivAt (fun r => ClockWave.defect κ (vary h X u r) i j p) 0 0 := by
  let Y := vary h X u
  have a : chartAt (Y 0) p.1 := (m.charts t).self_of_nhds
  have d := ClockResidual.admissible a (ClockJoint.metric (m.jets t)) (test i j)
  have q := (m.moving nz t e d).neg.div_const B
  rw [neg_zero,zero_div] at q
  apply q.congr_of_eventuallyEq
  filter_upwards [m.charts t] with r hr
  simp only [Pi.neg_apply,Y]
  rw [ClockResidual.metric (p := p) hr cal,neg_neg,mul_div_cancel_left₀ _ nz]

theorem Variation.matter (m : Variation B h I X u) (nz : B ≠ 0) (t : p.1 ∈ I) :
    HasDerivAt (fun r => TorusBalance.divergence (vary h X u r)
      (TorusBalance.gradient (vary h X u r)) p) 0 0 := by
  have d := (m.pointwise nz t p.2 (TorusDisplacement.scalar 1)).neg
  rw [neg_zero] at d
  apply d.congr_of_eventuallyEq
  filter_upwards [m.charts t] with r hr
  exact (neg_eq_iff_eq_neg.mpr (ClockResidual.matter (p := p) hr B)).symm

end Gravity.ClockSpatial
