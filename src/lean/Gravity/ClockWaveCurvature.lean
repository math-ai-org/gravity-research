module
public import Gravity.ClockWavePlane

/-! The intrinsic curvature comes from the coordinate potential, including
all lower-order connection terms. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockKinetic.Waves
open Filter Topology Set MeasureTheory
open scoped ContDiff

variable {a d : ℝ} (ha : a ≠ 0) (hd : d ≠ 0)

set_option maxHeartbeats 2400000 in
include ha hd in
theorem planeValue (b c l m k n w : ℝ) :
    a*d * Jet.potential b c 0 (cometric a d) (plane a d l m k n w) =
      2*b*(d*k+a*n+l*m) - c*a*d*w^2 := by
  simp [Jet.potential,plane,cometric,diag3,Jet.curv,Jet.christD,Jet.christ,Jet.lower,
    Jet.inverseD,Fin.sum_univ_three]
  field_simp
  ring


end Gravity.ClockKinetic.Waves
