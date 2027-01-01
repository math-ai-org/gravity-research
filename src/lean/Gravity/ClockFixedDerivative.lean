module
public import Gravity.ClockFixedData

/-! A zero variation of a smooth local coefficient also kills its
spatial derivative. The proof differentiates the first jet, so the
momentum constraint retains its derivative-of-momentum term. -/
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
open TorusContinuous (asZero)
open TorusBessel (add)
open TorusSynthesis (lowerZero)
open scoped RealInnerProductSpace
open ClockADM (assemble vertical row spatial readLapse)
open TorusCotangent (readShift lift)
open TorusADMOpen (lapse)
open TorusDensitized (entry)
open TorusTranslationForm (smoothSpace)
open ClockProbe (probe)
open ClockLocal (unit)
open TorusCoefficients (average)
open TorusComposition (compose)
variable {w : Data} {j : K × Index}
open ClockSpatial (probeField probeSmooth)
open TorusSpacetime (state)
open TorusChain (position)
open ClockLocal (Q pi pφ mixed)
open ClockSlice (phaseData)
variable (k : valid (order h) P) (g : Generates h B P U j)
open ClockLocal (derivative jet)
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def Still (x : ℝ → E) := HasDerivAt x 0 0

theorem Still.comp {x : ℝ → E} {f : E → F} (d : Still x)
    (l : DifferentiableAt ℝ f (x 0)) : Still (fun r => f (x r)) := by
  have m := l.hasFDerivAt.comp_hasDerivAt 0 d
  rw [map_zero] at m
  exact m

theorem gradientLaw {X Y : ℝ → Point} {V W : Point} {F : Point → E}
    (l : ContDiffAt ℝ ∞ F (X 0)) (a : HasDerivAt X V 0) (b : HasDerivAt Y W 0)
    (c : ∀ r, fderiv ℝ F (X r) (Y r) = 0) :
    Still (fun r : ℝ => fderiv ℝ F (X 0 + r • Y 0) (V+r • W)) := by
  have e := (l.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have m := (e.hasFDerivAt.comp_hasDerivAt 0 a).clm_apply b
  have d := m.unique ((hasDerivAt_const (0:ℝ) (0:E)).congr_of_eventuallyEq
    (Eventually.of_forall c))
  have r := (e.hasFDerivAt.comp_hasDerivAt_of_eq 0 (ClockSpatial.affine (X 0) (Y 0))
    (by simp)).clm_apply (ClockSpatial.affine V W)
  simp only [Function.comp_apply,zero_smul,add_zero] at r d
  rw [l.isSymmSndFDerivAt (by simp) (Y 0) V,d] at r
  exact r

theorem spaceLaw {F : Point → E} (l : ∀ z, ContDiffAt ℝ ∞ F (site h P z))
    (d : ∀ z, Still (fun r : ℝ => F (site h (P+r • U) z))) (z : Torus) (i : Axis) :
    Still (fun r : ℝ => fderiv ℝ F (site h (P+r • U) z) (ClockLocal.derivative h i (P+r • U) z)) := by
  have c (y) : fderiv ℝ F (site h P y) (site h U y) = 0 := by
    have a := ((l y).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0
      (ClockSpatial.affine (site h P y) (site h U y)) (by simp)
    exact a.unique (HasDerivAt.congr_of_eventuallyEq (d y)
      (Eventually.of_forall fun r => congrArg F (siteLine h P U y r).symm))
  have w := gradientLaw (X := fun r => site h P (line z i r))
    (Y := fun r => site h U (line z i r)) (by rw [lineZero]; exact l z)
    (ClockLocal.spatial h P z i) (ClockLocal.spatial h U z i) (fun _ => c _)
  rw [lineZero] at w
  have m (r : ℝ) :
      ClockLocal.derivative h i (P+r • U) z = ClockLocal.derivative h i P z + r • ClockLocal.derivative h i U z := by
    rw [map_add,map_smul];rfl
  simp only [siteLine,m]
  exact w

def normalize (B : ℝ) (q : Spatial) (v : Fin 6 → ℝ) :=
  let A := q⁻¹ * ClockSlice.recover B q v
  B • (A * q⁻¹ - A.trace • q⁻¹) * q

theorem normalized (B : ℝ) (q : Spatial) :
    ContDiff ℝ ∞ (normalize B q) := by
  have m := ClockLocal.matrix
  have t := ClockLocal.trace
  unfold normalize ClockSlice.recover
  fun_prop

include k g in
theorem fixedMixed (z : Torus) : Still (fun r : ℝ => mixed B (site h (P+r • U) z)) := by
  let f := normalize B (Q (site h P z))
  have l : Still (fun r : ℝ => pi B (site h (P+r • U) z)) := fixedPi k g z
  have e := l.comp (f := f) ((normalized B _).differentiable (by simp) _)
  simp only [mixed,ClockLocal.shape,ClockLocal.curvature,fixedQ k g]
  exact e

end Gravity.ClockTranslation
