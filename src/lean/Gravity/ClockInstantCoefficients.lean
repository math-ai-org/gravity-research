module
public import Gravity.ClockInstantSpatial

/-! Smooth spacetime coefficients of the initial ADM readings. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockJoint
open HarmonicJets (Index Vec Two)
open TorusParseval (Torus)
open TorusSpacetime (Field)
open TorusRegularPath (SpaceTime)
open TorusPartial TorusCoordinateField
open ClockSlice (Flat)
open Set Filter Topology
open scoped Matrix.Norms.Operator Matrix ContDiff
variable {z : Torus} {f g : ℝ → Event → ℝ} {p : Event} {Y : ℝ → Field}
open TorusADM (space Split Spatial)
open TorusCoordinates (Mat)
open TorusADMOpen (time drift)
open TorusJetDensity (good base)
open ClockADM (chartAt multiplier)
open ClockSlice (split correction term factor expansion)
variable {B κ : ℝ}
variable (a : Joint (fun r => J (Y r)) (0,z)) (c : chartAt (Y 0) 0)

open TorusSpatialDerivative (tr rows)

include a
theorem metricJoint : Joint (fun r => G (Y r)) (0,z) :=
  a.comp (g := base) TorusJetSmooth.field.contDiffAt

include c
theorem lapseJoint : Joint (fun r q => time (Y r) q.1 q.2) (0,z) :=
  (metricJoint a).comp (ClockADM.smoothLapse (split c z))

theorem volumeJoint : Joint (fun r q => ClockSlice.volume (Y r) q.1 q.2) (0,z) := by
  have d := ClockLocal.det
  exact ((metricJoint a).comp TorusTranslationForm.smoothSpace.contDiffAt).comp
    (d.contDiffAt.sqrt (split c z).positive.det_pos.ne')

theorem expansionJoint : Joint (fun r q => expansion (Y r) q.1 q.2) (0,z) := by
  have sp := split c z
  have k := (metricJoint a).comp TorusTranslationForm.smoothSpace.contDiffAt
  have v := k.comp (GraphRank.smoothInv sp.positive.isUnit)
  have w : Joint (fun r => Γ (Y r)) (0,z) :=
    a.comp (TorusJetSmooth.christoffel (TorusADM.chart sp))
  have u : Joint (fun r q => fun i : Fin 3 => Γ (Y r) q i.succ) (0,z) :=
    contDiffAt_pi.mpr fun i => contDiffAt_pi.mp w i.succ
  have l : Joint (fun r q => TorusADMFlux.second (time (Y r) q.1 q.2) (Γ (Y r) q)) (0,z) :=
    ContDiffAt.smul (lapseJoint a c) (u.comp rows.contDiff.contDiffAt)
  have w' : Joint (fun r q => (space (G (Y r) q))⁻¹ *
      TorusADMFlux.second (time (Y r) q.1 q.2) (Γ (Y r) q)) (0,z) := ContDiffAt.mul v l
  exact w'.comp tr.contDiff.contDiffAt

theorem correctionJoint : Joint (fun r => correction (Y r)) (0,z) := by
  simp only [ClockSlice.expand]
  exact sum fun i => ((metricJoint a).comp (ClockSlice.smoothFactor (split c z) i)).mul
    (contracted a (TorusADM.chart (split c z)) i)

theorem correctionZero (e : ∀ i, Vanishes (fun r => TorusRicci.clock (Y r) i) z) :
    Vanishes (fun r => correction (Y r)) z := by
  simp only [ClockSlice.expand]
  exact sumZero fun i => (e i).mul ((metricJoint a).comp (ClockSlice.smoothFactor (split c z) i))

theorem rowJoint (v : Vec) (i : Index) :
    Joint (fun r q => ClockADM.row (G (Y r) q) v i) (0,z) :=
  (metricJoint a).comp (contDiffAt_pi.mp (ClockADM.smoothRow (split c z) v) i)

theorem scaleJoint (B : ℝ) :
    Joint (fun r q => -B * M (Y r) q 0 0) (0,z) :=
  (constant (-B)).mul (density a (TorusADM.chart (split c z)) 0 0)

theorem multiplierZero {v : ℝ → Event → Vec} (e : ∀ i, Vanishes (fun r q => v r q i) z)
    (B : ℝ) (b : Vec) : Vanishes (fun r q => multiplier B (G (Y r) q) (v r q) b) z :=
  (sumZero fun i => (e i).mul (rowJoint a c b i)).mul (scaleJoint a c B)

end Gravity.ClockJoint
