module
public import Gravity.ClockPotentialFields
public import Gravity.ClockLocalMomentum

/-! Smoothness of the concrete potential on the positive metric cone. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff
open Jet (smooth adjoint partialGrad partialHess evaluate Triple Second)

namespace Potential
open Jet (Spatial firstJet secondJet hessianJet gradientJet)
open scoped Matrix.Norms.Operator

theorem smoothMetric : ContDiff ℝ ∞ metric := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  apply GraphCoordinates.matrix
  intro i j
  simp only [metric,Matrix.of_apply,tensor]
  fun_prop

theorem smoothUpper {x : X} (a : (metric x).PosDef) : ContDiffAt ℝ ∞ upper x := by
  have h := (GraphRank.smoothInv a.isUnit).comp x smoothMetric.contDiffAt
  exact contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
    (GraphLog.entry i j).contDiff.contDiffAt.comp x h

theorem smoothVolume {x : X} (a : (metric x).PosDef) : ContDiffAt ℝ ∞ volumeAt x :=
  (ClockLocal.det.comp smoothMetric).contDiffAt.sqrt a.det_pos.ne'

set_option maxHeartbeats 1200000 in
theorem smoothPotential :
    ContDiff ℝ ∞ (fun p : (ℝ × ℝ × ℝ) × Matrix3 × Spatial =>
      Jet.potential p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2) := by
  unfold Jet.potential Jet.curv Jet.christD Jet.inverseD Jet.christ Jet.lower
  fun_prop

namespace Coefficients
variable (C : Coefficients)

theorem smoothEnergy {p : Site} (a : (metric p.1).PosDef) : ContDiffAt ℝ ∞ C.energy p := by
  have h : ContDiff ℝ ∞ (fun y : Site => y.1 6) := by fun_prop
  have u := (smoothUpper a).comp (f := Prod.fst) p contDiffAt_fst
  have r := (smoothVolume a).comp (f := Prod.fst) p contDiffAt_fst
  have b := C.curvature.comp h
  have e := C.laplace.comp h
  have c := C.gradient.comp h
  have d := smoothPotential.contDiffAt.comp p
    ((b.prodMk (c.prodMk e)).contDiffAt.prodMk (u.prodMk contDiffAt_snd))
  exact r.mul (d.neg.sub (C.potential.comp h).contDiffAt)

end Coefficients
end Potential
end Gravity.ClockRecursion
