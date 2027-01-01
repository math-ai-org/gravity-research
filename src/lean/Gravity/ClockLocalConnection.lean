module
public import Gravity.ClockLocalMomentum

/-! First spatial derivatives of the true ADM metric and scalar.
All connection components below are computed from position modes. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockLocal
open TorusModes TorusContinuous TorusGradient
open TorusParseval (Torus volume48)
open TorusLocal (Point sample extract)
open TorusFrame (Components)
open TorusCoefficients (order)
open TorusJetDensity (base unpack)
open TorusCauchy (dx)
open TorusGraph (Slot)
open TorusADM (Spatial Split Shift space)
open TorusCoordinates (Mat)
open Set Filter Topology
open scoped Matrix.Norms.Operator Matrix ContDiff
variable {s : ℕ} (h : 6 ≤ s)
open HarmonicJets (Index Vec)
open TorusSliceMatter (volume)
open TorusCanonical (lowered)
open ClockSlice (valid phaseData)
variable {p : Point} {N B : ℝ} {β : Shift} (a : Split (base p) N β) (nz : B ≠ 0)
open TorusInduced (intrinsic firstKind)
open TorusGauss (localTerm riemann)
variable {x : Phase} (r : valid (order h) x)

def first (i j k : Fin 3) (p : Point) :=
  (space (grad p i) j k + space (grad p k) j i - space (grad p j) i k) / 2

def connection (i : Fin 3) (p : Point) :=
  (Q p)⁻¹ * Matrix.of (fun j k => first i j k p)

def scalarGrad (p : Point) (i : Fin 3) := p (some (some i)) 10

theorem metricRate (x : Phase) (z : Torus) (i j k : Fin 3) :
    dx i (fun y => Q (site h x y) j k) z = space (grad (site h x z) i) j k := by
  let L := (TorusDensitized.entry j.succ k.succ).comp unpack
  have d := L.hasFDerivAt.comp_hasDerivAt 0 (config h x z i)
  exact (d.const_add (HarmonicJets.η j.succ k.succ)).deriv

theorem gradientValue (B : ℝ) (z : Torus) :
    TorusSliceMatter.grad (phaseData (order h) B x r) z = scalarGrad (site h x z) := by
  funext i
  exact (hasDerivAt_pi.mp (config h x z i) 10).deriv

theorem firstValue (B : ℝ) (z : Torus) (i j k : Fin 3) :
    firstKind (phaseData (order h) B x r) z i j k = first i j k (site h x z) := by
  change (dx i (fun y => Q (site h x y) j k) z + dx k (fun y => Q (site h x y) j i) z -
    dx j (fun y => Q (site h x y) i k) z) / 2 = _
  rw [metricRate,metricRate,metricRate]
  rfl

theorem intrinsicValue (B : ℝ) (z : Torus) (i : Fin 3) :
    intrinsic (phaseData (order h) B x r) i z = connection i (site h x z) := by
  have e := funext fun j => funext (firstValue h r B z i j)
  rw [intrinsic,e]
  rfl

theorem smoothFirst (i j k : Fin 3) : ContDiff ℝ ∞ (first i j k) := by
  have l (i j k : Fin 3) : ContDiff ℝ ∞ (fun p => space (grad p i) j k) :=
    (GraphLog.entry j k).contDiff.comp (TorusTranslationForm.smoothSpace.comp
      (contDiff_pi.mp smoothGrad i))
  exact (((l i j k).add (l k j i)).sub (l j i k)).div_const _

include a in
theorem smoothConnection (i : Fin 3) : ContDiffAt ℝ ∞ (connection i) p :=
  (inverse a).mul (GraphCoordinates.matrix fun j k => (smoothFirst i j k).contDiffAt)

end Gravity.ClockLocal
