module
public import Gravity.ClockInvariant

/-! Start with values and time velocities, not the constraints or the
gauge residual. The Cauchy completion fixes the four time components. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockSlice
open TorusPartial TorusCoordinateField TorusBianchi
open TorusSpacetime (Field)
open HarmonicJets (Index Vec)
open TorusParseval (Torus)
open TorusADMOpen (time drift)
open TorusCauchy (Data dx lie)
open TorusADM (space Split Shift Spatial)
open TorusCoordinates (Mat)
open ClockADM (chartAt)
open Set Filter Topology
open scoped Matrix.Norms.Operator Matrix
variable {X : Field} {t : ℝ}
open TorusCauchy (position speed first)
open TorusInitialSlice (rawPosition rawSpeed)
open TorusCoordinates (raw)
open TorusJetDensity (tangent)
variable {D : Data}

def Starts (D : Data) (X : Field) (t : ℝ) :=
  ∀ z, field X (t,z) = position D z ∧ diff 0 (field X) (t,z) = speed D z

variable (a : chartAt X t) (r : Starts D X t)
include r

theorem startMetric (z : Torus) : G X (t,z) = TorusCauchy.metric D z := by
  change TorusBasis.flat + Matrix.of (raw (field X (t,z))).1 = _
  rw [(r z).1,rawPosition]
  exact add_sub_cancel _ _

theorem startScalar (z : Torus) : scalar X (t,z) = D.φ z := by
  change (raw (field X (t,z))).2 = _
  rw [(r z).1,rawPosition]

theorem startTime (z : Torus) : time X t z = D.N z := by
  change TorusADMOpen.lapse (G X (t,z)) = _
  rw [startMetric r,ClockADM.readLapse (TorusCauchy.split D z)]

theorem startShift (z : Torus) : drift X t z = D.β z := by
  change TorusCotangent.shift (G X (t,z)) = _
  rw [startMetric r,TorusCotangent.readShift (TorusCauchy.split D z)]

include a

theorem startVelocity (z : Torus) : J X (t,z) none = speed D z := by
  obtain ⟨_,_,ht,v,_⟩ := a
  exact (fieldDiff v (p := (t,z)) ht 0).symm.trans (r z).2

theorem startJet (z : Torus) : tangent (J X (t,z)) = first D z := by
  obtain ⟨_,_,ht,v,_⟩ := id a
  funext i
  cases i using Fin.cases with
  | zero =>
    change Matrix.of (raw (J X (t,z) none)).1 = _
    rw [startVelocity a r,rawSpeed]
    rfl
  | succ i =>
    rw [← metricDiff v (p := (t,z)) ht,spatial (metricSmooth v ht),TorusSliceDiff.direction]
    simp only [startMetric r]

theorem startGauge (z : Torus) : C X (t,z) = 0 := by
  have u := TorusADM.chart (split a z)
  have e : C X (t,z) = TorusGaugeData.clock (G X (t,z))⁻¹ (tangent (J X (t,z))) :=
    (TorusConnection.gauge (TorusJetDensity.regular u) (TorusTetrad.symmetry _)
      (TorusJetDensity.sym _)).trans
      (TorusGaugeData.identify (TorusDensitized.unit (TorusJetDensity.regular u)) _)
  rw [e,startMetric r,startJet a r,TorusCauchy.harmonic]

theorem startGradient (z : Torus) : w X (t,z) = TorusCauchy.gradient D z := by
  obtain ⟨_,o,ht,v,b⟩ := id a
  funext i
  cases i using Fin.cases with
  | zero =>
    change (raw (J X (t,z) none)).2 = _
    rw [startVelocity a r,rawSpeed]
  | succ i =>
    rw [← scalarDiff v (p := (t,z)) ht,
      spatial (TorusBalance.scalarSmooth (TorusBianchi.region o v b) ht)]
    simp only [startScalar r,TorusCauchy.gradient,Fin.cons_succ]

end Gravity.ClockSlice
