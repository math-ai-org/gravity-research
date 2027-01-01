module
public import Gravity.ClockVertical
public import Gravity.ClockBackground

/-! Pointwise clock readout along a curve of spacetime fields. The
curve need not consist of solutions of the field equations. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockADM
open TorusConnection TorusShiftRate TorusDensitized TorusCotangent TorusNormalTrace
open TorusJetCoefficients (pairing flux)
open TorusADM (Split space Shift Spatial normal)
open TorusCoordinates (Mat)
open TorusPivot (Symmetric)
open HarmonicJets (Index Vec)
open scoped Matrix.Norms.Operator Matrix ContDiff Topology
open TorusJetDensity TorusTranslationForm
open TorusFrame (Components)
open TorusCoefficients (order)
open TorusSpacetime (Field)
open TorusParseval (Torus)
open TorusHamiltonian (metric mom)
open TorusModes (Phase)
open TorusADMOpen (lapse)
open Filter

open TorusPartial (Event)
open TorusCoordinateField (G C)
open TorusRecovery (spacetime SplitField)
open TorusADMOpen (time drift)
open TorusDynamical (lift)
variable {s : ℕ} {t : ℝ} {B : ℝ} {Y : ℝ → Field}

def chartAt (X : Field) (t : ℝ) :=
  ∃ I : Set ℝ, IsOpen I ∧ t ∈ I ∧ TorusSpacetime.Smooth I X ∧
    SplitField I X (time X) (drift X)

def sampled (h : 6 ≤ s) (B : ℝ) (X : Field) (t : ℝ) (z : Torus) :=
  lambda (order h) B (TorusDynamical.lift B h X t) z

theorem measure {X : Field} (h : 6 ≤ s) (nz : B ≠ 0) (a : chartAt X t)
    (z : Torus) (f : Vec) :
    sampled h B X t z f = multiplier B (spacetime X t z) (C X (t,z)) f := by
  obtain ⟨I,o,ht,u,b⟩ := a
  exact site h nz o u (fun r hr w => TorusADM.chart (b r hr w)) ht z (b t ht z) f

theorem variationIff (h : 6 ≤ s) (nz : B ≠ 0)
    (a : ∀ᶠ r in 𝓝 (0:ℝ), chartAt (Y r) t) (z : Torus)
    (d : ContinuousAt (fun r => spacetime (Y r) t z) 0) {v : Vec}
    (c : HasDerivAt (fun r => C (Y r) (t,z)) v 0) (zero : C (Y 0) (t,z) = 0) :
    (∀ f, HasDerivAt (fun r => sampled h B (Y r) t z f) 0 0) ↔ v = 0 := by
  obtain ⟨I,_,ht,_,b⟩ := a.self_of_nhds
  have m := b _ ht z
  have sy : Symmetric (spacetime (Y 0) t z) := TorusTetrad.symmetry _
  have e (f : Vec) : HasDerivAt (fun r => sampled h B (Y r) t z f)
      (multiplier B (spacetime (Y 0) t z) v f) 0 :=
    (differential m sy d c zero B f).congr_of_eventuallyEq
      (a.mono fun r hr => measure h nz hr z f)
  rw [← nondegenerate m sy nz v]
  exact forall_congr' fun f => ⟨fun h => (e f).unique h,fun he => by simpa only [he] using e f⟩

end Gravity.ClockADM
