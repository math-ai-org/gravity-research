module
public import Gravity.ClockPhaseJet

/-! The clock density is a smooth function of the metric, its three
spatial derivatives and the unshifted canonical momentum. -/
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
open TorusDensitized (entry)
open TorusTranslationForm (smoothSpace smoothShift)
open TorusADMOpen (lapse)
open ClockADM (row vertical column)
variable {p : Point} {N : ℝ} {β : Shift} (a : Split (base p) N β)

def Q (p : Point) := space (base p)
def grad (p : Point) (i : Fin 3) := unpack (p (some (some i)))
def clock (B : ℝ) (f : Vec) (p : Point) :=
  ClockADM.reading B (base p) (grad p) (p none) f

theorem clockValue (x : Phase) (z : Torus) (B : ℝ) (f : Vec) :
    ClockADM.lambda (order h) B x z f = clock B f (site h x z) := rfl

theorem smoothQ : ContDiff ℝ ∞ Q := smoothSpace.comp TorusJetSmooth.field
theorem smoothGrad : ContDiff ℝ ∞ grad := by unfold grad;fun_prop

include a in
theorem smoothVertical (f : Vec) :
    ContDiffAt ℝ ∞ (fun p => vertical (base p) (row (base p) f)) p := by
  have b := TorusJetSmooth.field.contDiffAt (x := p)
  have r := (ClockADM.smoothRow a f).comp p b
  have c : ContDiffAt ℝ ∞ (fun p => column (row (base p) f)) p := by
    apply GraphCoordinates.matrix
    intro i j
    by_cases e : j = 0
    · simpa only [column,Matrix.of_apply,ite_eq_left e] using! contDiffAt_pi.mp r i
    simp only [column,Matrix.of_apply,ite_eq_right e]
    exact contDiffAt_const
  have l : ContDiffAt ℝ ∞ (fun p => (column (row (base p) f))ᵀ) p :=
    GraphCoordinates.matrix fun i j => (entry j i).contDiff.contDiffAt.comp p c
  exact (b.mul c).add (l.mul b)

include a

theorem negative : (base p).det < 0 :=
  TorusCotangent.negative a (TorusTetrad.symmetry _)

theorem smoothClock (B : ℝ) (f : Vec) : ContDiffAt ℝ ∞ (clock B f) p := by
  have b := TorusJetSmooth.field.contDiffAt (x := p)
  have l := (ClockADM.smoothLapse a).comp p b
  have k := smoothShift a.positive.isUnit
  have g := smoothGrad.contDiffAt (x := p)
  have v : ContDiffAt ℝ ∞ (fun p => p none) p := by fun_prop
  have e := TorusTranslationForm.encode.contDiff.contDiffAt.comp p (smoothVertical a f)
  have d : ContDiffAt ℝ ∞ (fun p => TorusCotangent.div (base p) (grad p)) p := by
    apply ContDiffAt.sum
    intro j _
    exact contDiffAt_pi.mp (((k.fderiv_right (m := ∞) (by simp)).comp p b).clm_apply
      (contDiffAt_pi.mp g j)) j
  have m := TorusDensitized.smooth (negative a)
  have w := (entry 0 0).contDiff.contDiffAt (n := ∞) (x := TorusDensitized.H (base p))
  have z : lapse (base p) ≠ 0 := by rw [ClockADM.readLapse a]; exact a.lapse.ne'
  apply ContDiffAt.sub (ContDiffAt.sum fun j _ =>
    (contDiffAt_pi.mp v j).mul (contDiffAt_pi.mp e j))
  apply ContDiffAt.mul contDiffAt_const
  apply ContDiffAt.add
  · apply ContDiffAt.mul _ d
    apply ContDiffAt.mul
    · exact w.comp p (m.comp p b)
    exact contDiffAt_const.div l z
  apply ContDiffAt.sum
  intro j _
  apply ContDiffAt.mul contDiffAt_const
  exact (entry 0 0).contDiff.contDiffAt.comp p
    (((m.fderiv_right (m := ∞) (by simp)).comp p b).clm_apply (contDiffAt_pi.mp g j))

end Gravity.ClockLocal
