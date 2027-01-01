module
public import Gravity.ClockLocalConnection

/-! The Ricci scalar as a smooth function of the two-jet, with the
same curvature signs and contraction as the geometric definition. -/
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
variable {y : Jet} (m : Split (base (y none)) N β)

def term (i j b l : Fin 3) (y : Jet) :=
  fderiv ℝ (fun p => connection j p b l) (y none) (y (some i)) +
    (connection i (y none) * connection j (y none)) b l

def ricci (y : Jet) :=
  ∑ i, ∑ j, ∑ l, (term i j i l y - term j i i l y) * (Q (y none))⁻¹ l j

theorem termValue (B : ℝ) (z : Torus) (i j b l : Fin 3) :
    localTerm (phaseData (order h) B x r) z i j b l = term i j b l (jet h x z) := by
  obtain ⟨_,_,s⟩ := r z
  simp only [localTerm,intrinsicValue h r B]
  exact congrArg (· + (connection i (site h x z) * connection j (site h x z)) b l)
    (chain h x z i (f := fun p => connection j p b l)
      ((GraphLog.entry b l).contDiff.contDiffAt.comp _ (smoothConnection (p := site h x z) s j)))

theorem ricciValue (B : ℝ) (z : Torus) :
    TorusGaussTrace.scalar (phaseData (order h) B x r) z = ricci (jet h x z) := by
  simp only [TorusGaussTrace.scalar,riemann,termValue h r B]
  rfl

theorem slot (i : Option (Fin 3)) : ContDiff ℝ ∞ (fun y : Jet => y i) := by fun_prop

include m

theorem smoothTerm (i j b l : Fin 3) : ContDiffAt ℝ ∞ (term i j b l) y := by
  have a := smoothConnection m i
  have c := smoothConnection m j
  have e : ContDiffAt ℝ ∞ (fun p => connection j p b l) (y none) :=
    (GraphLog.entry b l).contDiff.contDiffAt.comp _ c
  have u := (slot none).contDiffAt (x := y)
  have prod := (a.mul c).comp y u
  have coeff := (GraphLog.entry b l).contDiff.contDiffAt.comp y prod
  exact (((e.fderiv_right (m := ∞) (by simp)).comp y u).clm_apply
    (slot (some i)).contDiffAt).add coeff

theorem smoothRicci : ContDiffAt ℝ ∞ ricci y := by
  apply ContDiffAt.sum
  intro i _
  apply ContDiffAt.sum
  intro j _
  apply ContDiffAt.sum
  intro l _
  have q := (inverse m).comp y (slot none).contDiffAt
  have c := (GraphLog.entry l j).contDiff.contDiffAt.comp y q
  exact ((smoothTerm m i j i l).sub (smoothTerm m j i i l)).mul c

end Gravity.ClockLocal
