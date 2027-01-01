module
public import Gravity.ClockInstantCoefficients

/-! Pointwise comparison of the phase constraint and the true
normal projection, including the momentum translation. -/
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

def offset (B : ℝ) (v : Vec) (X : Field) (q : Event) :=
  v 0 * (ClockSlice.volume X q.1 q.2 * B *
    (-4 * expansion X q.1 q.2 - 6 * correction X q) * correction X q) +
  ∑ i : Fin 3, v i.succ * (4 * B * ClockSlice.volume X q.1 q.2 * diff i.succ (correction X) q)

theorem offsetZero (a : ∀ z, Joint (fun r => J (Y r)) (0,z)) (c : chartAt (Y 0) 0)
    (e : ∀ z i, Vanishes (fun r => TorusRicci.clock (Y r) i) z) (B : ℝ) (v : Vec) (z : Torus) :
    Vanishes (fun r => offset B v (Y r)) z := by
  have h := fun y => correctionZero (a y) c (e y)
  have k := volumeJoint (a z) c
  have d := ((constant (-4)).mul (expansionJoint (a z) c)).sub
    ((constant 6).mul (h z).reg)
  exact (((h z).mul ((k.mul (constant B)).mul d)).mul (constant (v 0))).add
    (sumZero fun i => ((spatialZero h z i).mul ((constant (4*B)).mul k)).mul (constant (v i.succ)))

def pulse (B κ : ℝ) (v : Vec) (X : Field) (q : Event) :=
  -2 * time X q.1 q.2 * multiplier B (G X q) (ClockWave.projected κ X q) v + offset B v X q

theorem value {s : ℕ} (h : 6 ≤ s) (nz : B ≠ 0) (cal : 2*B*κ = 1)
    {X : Field} {t : ℝ} (m : chartAt X t) (z : Torus) (v : Vec) :
    ClockSlice.constraint (TorusCoefficients.order h) B (TorusDynamical.lift B h X t) z v =
      pulse B κ v X (t,z) := by
  have r : smooth (correction X) (t,z) := by
    rw [ClockSlice.expand]
    exact TorusRules.sum (ClockSlice.smoothTerm m z)
  rw [ClockSlice.liftConstraint h nz m, pulse, ← ClockSlice.conversion cal m]
  have b := ClockSlice.delta m nz z v
  rw [sub_eq_iff_eq_add,add_comm] at b
  simpa only [offset,ClockSlice.spatial r] using b

theorem pulseZero (a : ∀ z, Joint (fun r => J (Y r)) (0,z)) (c : chartAt (Y 0) 0)
    (e : ∀ z i, Vanishes (fun r => TorusRicci.clock (Y r) i) z)
    (b : ∀ i, Vanishes (fun r q => ClockWave.projected κ (Y r) q i) z)
    (B : ℝ) (v : Vec) : Vanishes (fun r => pulse B κ v (Y r)) z :=
  ((multiplierZero (a z) c (v := fun r => ClockWave.projected κ (Y r)) b B v).mul
    ((constant (-2)).mul (lapseJoint (a z) c))).add (offsetZero a c e B v z)

end Gravity.ClockJoint
