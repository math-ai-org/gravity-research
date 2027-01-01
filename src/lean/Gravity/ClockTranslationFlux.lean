module
public import Gravity.ClockPeriodicBoundary

/-! Continuity and cancellation of the boundary term on phase
directions at the regularity of the variational flow. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockTranslation
open TorusFrame (Components)
open TorusLocal (Point)
open TorusWave (d Axis)
open Filter Topology
open scoped ContDiff
variable {q e u v : Components} {A S : Components → ℝ}
  {x y z : ℝ → Components} {p a b : Point} {B : ℝ}
open TorusCoordinates (Mat)
open TorusADM (Split Shift Spatial space)
open TorusTranslationForm (encode smoothShift)
open TorusJetDensity (base unpack)
open TorusCotangent (shift)
open TorusDensitized (H entry)
open TorusLocal (metric)
open HarmonicJets (Index Vec)
open scoped Matrix.Norms.Operator Matrix
variable {N : ℝ} {β : Shift}
open TorusParseval (Torus volume48 K Component)
open TorusModes (Phase symplectic lower)
open TorusTail (smoother)
open ClockLocal (site line)
open TorusGenerator (axis)
open TorusCoefficients (order)
open MeasureTheory Set
variable {s : ℕ} (h : 6 ≤ s) {P U W : Phase}
open ClockSlice (valid)
variable {h : 6 ≤ s}

variable {Q V R L F M : Torus → Components}

theorem regular {Q : Torus → Components} (k : Continuous Q)
    (l : ∀ z, ContDiffAt ℝ ∞ A (Q z)) :
    Continuous (fun z => D A (Q z)) ∧ Continuous (fun z => DD A (Q z)) := by
  have a (z) : ContDiffAt ℝ ∞ (D A) (Q z) := (l z).fderiv_right (by simp)
  constructor
  · exact continuous_iff_continuousAt.mpr fun z => (a z).continuousAt.comp k.continuousAt
  exact continuous_iff_continuousAt.mpr fun z =>
    ((a z).continuousAt_fderiv (by simp)).comp k.continuousAt

theorem changeCont (k : Continuous Q) (l : ∀ z, Domain (Q z)) (B : ℝ) (i : Axis)
    (v : Continuous V) (r : Continuous R) (b : Continuous L) (f : Continuous F)
    (m : Continuous M) :
    Continuous (fun z => change (density B) (drift i) (Q z) (V z) (R z) (L z) (F z) (M z)) := by
  obtain ⟨c,d⟩ := regular k (fun z => smoothDensity (l z) B)
  obtain ⟨u,w⟩ := regular k (fun z => smoothDrift (l z) i)
  unfold change increment
  fun_prop

theorem wedgeCont (k : Continuous Q) (l : ∀ z, Domain (Q z)) (B : ℝ) (i : Axis)
    (v : Continuous V) (r : Continuous R) :
    Continuous (fun z => wedge (density B) (drift i) (Q z) (V z) (R z)) := by
  have c := (regular k (fun z => smoothDensity (l z) B)).1
  have u := (regular k (fun z => smoothDrift (l z) i)).1
  unfold wedge
  fun_prop

def value (h : 6 ≤ s) (P : Phase) (z : Torus) := coords (site h P z)
def slope (h : 6 ≤ s) (P : Phase) (i : Axis) (z : Torus) := grad (site h P z) i

theorem cont (h : 6 ≤ s) (P : Phase) : Continuous (value h P) :=
  (continuous_apply _).comp (site h P).continuous

theorem contSlope (h : 6 ≤ s) (P : Phase) (i : Axis) : Continuous (slope h P i) :=
  (continuous_apply (d i)).comp (site h P).continuous

def flux (h : 6 ≤ s) (B : ℝ) (P U W : Phase) (i : Axis) (z : Torus) :=
  change (density B) (drift i) (value h P z) (slope h P i z)
    (value h W z) (slope h W i z) (value h U z) (slope h U i z)

theorem boundary (k : valid (order h) P) (B : ℝ) (U W : Phase) (i : Axis) :
    Continuous (flux h B P U W i) ∧ (∫ z, flux h B P U W i z ∂volume48) = 0 := by
  have a (z) : Domain (value h P z) := k z
  have c := changeCont (cont h P) a B i (contSlope h P i) (cont h W) (contSlope h W i)
    (cont h U) (contSlope h U i)
  refine ⟨c,periodic i (wedgeCont (cont h P) a B i (cont h W) (cont h U)) c ?_⟩
  intro z
  have l := a (line z i 0)
  have e := transport (x := fun r => value h P (line z i r)) (smoothDensity l B)
    (smoothDrift l i) (ClockLocal.config h P z i) (ClockLocal.config h W z i)
    (ClockLocal.config h U z i)
  rw [lineZero] at e
  exact e
end Gravity.ClockTranslation
