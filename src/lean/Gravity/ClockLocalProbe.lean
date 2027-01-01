module
public import Gravity.ClockConstraintSmooth

/-! Smeared ADM pulses on the untruncated phase space. The tests
use the same H⁶ weights as the separation theorem. -/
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

open TorusParseval (K)
open ClockProbe (probe test)
open TorusComposition (compose)
open TorusCoefficients (average)

def profile (k : K) : C(Torus,ℝ) :=
  ⟨probe k,by unfold probe;fun_prop⟩

def unit (i : Index) : Vec := Pi.single i 1

def constraintMap (B : ℝ) (j : K × Index) (x : Phase) :=
  profile j.1 * compose (constraint B (unit j.2)) (jet h x)

def clockMap (B : ℝ) (j : K × Index) (x : Phase) :=
  profile j.1 * compose (clock B (unit j.2)) (site h x)

theorem scaleClock (B : ℝ) (p : Point) (u : Vec) (c : ℝ) :
    clock B (c • u) p = c * clock B u p := by
  have l : ClockADM.row (base p) (c • u) = c • ClockADM.row (base p) u := by
    funext i
    cases i using Fin.cases <;> simp [ClockADM.row,ClockADM.along] <;> ring
  have e : ClockADM.column (c • ClockADM.row (base p) u) =
      c • ClockADM.column (ClockADM.row (base p) u) := by
    ext i j
    by_cases q : j = 0 <;> simp [ClockADM.column,q]
  have a : ClockADM.vertical (base p) (ClockADM.row (base p) (c • u)) =
      c • ClockADM.vertical (base p) (ClockADM.row (base p) u) := by
    simp only [ClockADM.vertical,l,e,Matrix.mul_smul,Matrix.transpose_smul,Matrix.smul_mul,smul_add]
  unfold clock ClockADM.reading
  change _ ⬝ᵥ TorusTranslationForm.encode (ClockADM.vertical (base p)
    (ClockADM.row (base p) (c • u))) - _ = _
  rw [a,map_smul,dotProduct_smul]
  simp only [ClockADM.row,ClockADM.offset,Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum]
  ring

include r

theorem splitAt (z : Torus) : ∃ n b, Split (base (site h x z)) n b := r z

theorem smoothG (B : ℝ) (j : K × Index) : ContDiffAt ℝ ∞ (clockMap h B j) x := by
  have c (z : Torus) : ContDiffAt ℝ ∞ (clock B (unit j.2)) (site h x z) := by
    obtain ⟨_,_,l⟩ := splitAt h r z
    exact smoothClock l _ _
  exact contDiffAt_const.mul ((TorusComposition.smooth c).comp x (site h).contDiff.contDiffAt)

theorem valueG (B : ℝ) (j : K × Index) (z : Torus) :
    ClockADM.lambda (order h) B x z (test j z) = clockMap h B j x z := by
  have c (w : Torus) : ContinuousAt (clock B (unit j.2)) (site h x w) := by
    obtain ⟨_,_,l⟩ := splitAt h r w
    exact (smoothClock l _ _).continuousAt
  rw [clockValue h,clockMap,mul_apply,TorusComposition.value c,test,scaleClock]
  rfl

include nz

theorem smoothDensity (j : K × Index) (z : Torus) :
    ContDiffAt ℝ ∞ (constraint B (unit j.2)) (jet h x z) := by
  obtain ⟨_,_,l⟩ := splitAt h r z
  exact smoothConstraint (y := jet h x z) nz l _

theorem smoothC (j : K × Index) : ContDiffAt ℝ ∞ (constraintMap h B j) x :=
  contDiffAt_const.mul ((TorusComposition.smooth (smoothDensity h nz r j)).comp x
    (jet h).contDiff.contDiffAt)

theorem valueC (j : K × Index) (z : Torus) :
    ClockSlice.constraint (order h) B x z (test j z) = constraintMap h B j x z := by
  rw [constraintValue h nz r,constraintMap,mul_apply,
    TorusComposition.value (fun w => (smoothDensity h nz r j w).continuousAt)]
  change constraint B (probe j.1 z • unit j.2) _ = probe j.1 z * _
  simp only [constraint,Pi.smul_apply,smul_eq_mul,mul_add,Finset.mul_sum,mul_assoc]

end Gravity.ClockLocal
