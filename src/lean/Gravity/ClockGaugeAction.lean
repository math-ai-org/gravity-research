module
public import Gravity.ClockADMOneForm

/-! The measured clock has a canonical configuration term and
a moving-frame term. Both occur in the generating identity. -/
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

def vary (w : Data) (q : Components) := fderiv ℝ (fun x => direction x w) q

def rate (B : ℝ) (w : Data) (p a : Point) :=
  delta B p a (direction (coords p) w) + translated B p (vary w (coords p) (coords a))

theorem rateLaw (k : Domain (coords p)) (B : ℝ) (a : Point) (w : Data) :
    HasDerivAt (fun r : ℝ =>
      translated B (p+r • a) (direction (coords (p+r • a)) w)) (rate B w p a) 0 := by
  have j := (((smoothDirection k w).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 (ClockSpatial.affine (coords p) (coords a)) (by simp))
  have l := moving k B a j
  simp only [Function.comp_apply,zero_smul,add_zero] at l
  exact l

theorem clockRate (k : Domain (coords p)) (B : ℝ) (a : Point) (f : Vec) :
    fderiv ℝ (ClockLocal.clock B f) p a = rate B (time f) p a := by
  have l : ContDiffAt ℝ ∞ (ClockLocal.clock B f) p := by
    obtain ⟨_,_,m⟩ := k
    exact ClockLocal.smoothClock m _ _
  have e := (l.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 (ClockSpatial.affine p a) (by simp)
  apply e.unique
  apply (rateLaw k B a (time f)).congr_of_eventuallyEq
  have m : ∀ᶠ r : ℝ in 𝓝 0, Domain (coords p + r • coords a) :=
    (ClockSpatial.affine (coords p) (coords a)).continuousAt.eventually (by simpa using near k)
  exact m.mono fun r hr => (clock (p := p+r • a) hr B f).symm

def Generates (h : 6 ≤ s) (B : ℝ) (P U : Phase) (j : K × Index) :=
  ∀ W, symplectic 0 (smoother s U) (smoother s W) = fderiv ℝ (ClockLocal.G h B j) P W

theorem action (k : valid (order h) P) (B : ℝ) (j : K × Index) (W : Phase) :
    fderiv ℝ (ClockLocal.G h B j) P W =
      ∫ z, probe j.1 z * rate B (time (unit j.2)) (site h P z) (site h W z) ∂volume48 := by
  let F := ClockLocal.clock B (unit j.2)
  have d (z) : ContDiffAt ℝ ∞ F (site h P z) := by
    obtain ⟨_,_,l⟩ := ClockLocal.splitAt h k z
    exact ClockLocal.smoothClock l _ _
  have e := (TorusComposition.derivative (fun z => (d z).of_le (by simp))).comp P (site h).hasFDerivAt
  have m := average.hasFDerivAt.comp P (e.const_mul (ClockLocal.profile j.1))
  change fderiv ℝ (fun y => average (ClockLocal.profile j.1 * compose F (site h y))) P W = _
  rw [show fderiv ℝ (fun y => average (ClockLocal.profile j.1 * compose F (site h y))) P = _
    from m.fderiv]
  apply integral_congr_ae
  filter_upwards with z
  change probe j.1 z * (compose (fderiv ℝ F) (site h P) z) (site h W z) = _
  rw [TorusComposition.value (fun a => (d a).continuousAt_fderiv (by simp))]
  exact congrArg (probe j.1 z * ·) (clockRate (p := site h P z) (k z) B _ _)

end Gravity.ClockTranslation
