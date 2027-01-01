module
public import Gravity.ClockLocalClock

/-! Smoothness of the mixed ADM momentum on the regular chart.
The translation includes its spatial derivative term. -/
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

def radius (p : Point) := Real.sqrt (Q p).det
def pi (B : ℝ) (p : Point) := TorusTranslationForm.pi B (base p) (grad p) (p none)
def curvature (B : ℝ) (p : Point) := ClockSlice.recover B (Q p) (pi B p)
def shape (B : ℝ) (p : Point) := (Q p)⁻¹ * curvature B p
def mixed (B : ℝ) (p : Point) :=
  B • (shape B p * (Q p)⁻¹ - (shape B p).trace • (Q p)⁻¹) * Q p

theorem mixedValue (B : ℝ) {x : Phase} (r : valid (order h) x) (z : Torus) :
    lowered B (phaseData (order h) B x r) z = mixed B (site h x z) := rfl

theorem trace : ContDiff ℝ ∞ (fun M : Spatial => M.trace) :=
  ContDiff.sum fun i _ => (GraphLog.entry i i).contDiff

theorem det : ContDiff ℝ ∞ (fun M : Spatial => M.det) := by
  simp only [Matrix.det_apply']
  have e (M : Spatial) (i j : Fin 3) : M i j = GraphLog.entry i j M := rfl
  simp only [e]
  fun_prop

theorem matrix : ContDiff ℝ ∞ ClockSlice.matrix := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  apply GraphCoordinates.matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [ClockSlice.matrix,GraphSites.sym] <;> fun_prop

include a

theorem inverse : ContDiffAt ℝ ∞ (fun p => (Q p)⁻¹) p :=
  (GraphRank.smoothInv a.positive.isUnit).comp p smoothQ.contDiffAt

theorem positive : 0 < radius p := Real.sqrt_pos.mpr a.positive.det_pos

theorem smoothRadius : ContDiffAt ℝ ∞ radius p :=
  (det.comp smoothQ).contDiffAt.sqrt a.positive.det_pos.ne'

theorem smoothPi (B : ℝ) : ContDiffAt ℝ ∞ (pi B) p := by
  have c : ContDiffAt ℝ ∞ (fun p => p none) p := by fun_prop
  exact contDiffAt_pi.mpr (TorusTranslationForm.smooth (negative a) a.positive.isUnit
    TorusJetSmooth.field.contDiffAt smoothGrad.contDiffAt c B)

include nz

theorem smoothCurvature : ContDiffAt ℝ ∞ (curvature B) p := by
  have m := matrix.contDiffAt.comp p (smoothPi a B)
  have r := smoothQ.contDiffAt (x := p)
  have t := trace.contDiffAt.comp p (m.mul r)
  have k : ContDiffAt ℝ ∞ (fun x => (B * radius x)⁻¹) p :=
    (contDiffAt_const.mul (smoothRadius a)).inv (mul_ne_zero nz (positive a).ne')
  exact k.smul (((r.mul m).mul r).sub ((t.div_const 2).smul r))

theorem smoothMixed : ContDiffAt ℝ ∞ (mixed B) p := by
  have k := inverse a
  have m := k.mul (smoothCurvature a nz)
  have b : ContDiffAt ℝ ∞ (fun _ => B) p := contDiffAt_const
  exact (b.smul ((m.mul k).sub
    ((trace.contDiffAt.comp p m).smul k))).mul smoothQ.contDiffAt

end Gravity.ClockLocal
