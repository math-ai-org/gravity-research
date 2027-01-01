module
public import Gravity.ClockFixedDerivative

/-! Along the affine phase variation the ADM pulse depends only on
the mixed momentum and its spatial derivative. All its other inputs
are fixed, even away from the constraint surface. -/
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
open TorusCauchy (dx)
open TorusSliceMatter (volume)
open TorusInduced (intrinsic)
open TorusCanonical (lowered)
open ClockLocal (jet)
variable (nz : B ≠ 0)

abbrev MixedJet := Spatial × (Axis → Spatial)

def current (h : 6 ≤ s) (B : ℝ) (z : Torus) (P : Phase) : MixedJet :=
  (mixed B (site h P z),fun i =>
    fderiv ℝ (mixed B) (site h P z) (ClockLocal.derivative h i P z))

def readout (B : ℝ) (d : TorusCauchy.Data) (z : Torus) (f : Vec) (x : MixedJet) :=
  f 0 * (volume d z * ((x.1 * x.1).trace / B - x.1.trace ^ 2 / (2 * B) -
    B * TorusGaussTrace.scalar d z) + (d.π z)^2 / (2 * volume d z) +
      volume d z / 2 * TorusSliceMatter.norm d z) +
    ∑ j : Axis, f j.succ * (-2 * volume d z *
      (∑ i, (x.2 i + intrinsic d i z * x.1 - x.1 * intrinsic d i z) i j) +
        d.π z * TorusSliceMatter.grad d z j)

theorem evaluated (B : ℝ) (d : TorusCauchy.Data) (z : Torus) (f : Vec) :
    ContDiff ℝ ∞ (readout B d z f) := by
  have t := ClockLocal.trace
  have e (M : Spatial) (i j : Axis) : M i j = GraphLog.entry i j M := rfl
  unfold readout
  simp only [e]
  fun_prop

theorem frozen {d r : TorusCauchy.Data} (a : r.q = d.q) (b : r.φ = d.φ) (c : r.π = d.π)
    (B : ℝ) (z : Torus) (f : Vec) (x : MixedJet) :
    readout B r z f x = readout B d z f x := by
  have m : TorusInduced.firstKind r = TorusInduced.firstKind d := by
    funext z i j k; simp only [TorusInduced.firstKind,a]
  have l : TorusSliceMatter.grad r = TorusSliceMatter.grad d := by
    funext z i; simp only [TorusSliceMatter.grad,b]
  simp only [readout,TorusSliceMatter.volume,TorusGaussTrace.scalar,TorusGauss.riemann,
    TorusGauss.localTerm,intrinsic,m,TorusSliceMatter.norm,l,a,c]

include k nz in
theorem readPulse (z : Torus) (f : Vec) :
    ClockSlice.constraint (order h) B P z f =
      readout B (phaseData (order h) B P k) z f (current h B z P) := by
  obtain ⟨_,_,m⟩ := ClockLocal.splitAt h k z
  let R := phaseData (order h) B P k
  have l : lowered B R = fun y => mixed B (site h P y) := funext (ClockLocal.mixedValue h B k)
  have d (i) : dx i (lowered B R) z =
      fderiv ℝ (mixed B) (site h P z) (ClockLocal.derivative h i P z) := by
    rw [l]; exact ClockLocal.chain h P z i (ClockLocal.smoothMixed m nz)
  rw [ClockSlice.constraint,dite_eq_left k]
  change ClockSlice.pulse B R z f = _
  simp only [ClockSlice.pulse,TorusCanonical.H,TorusCanonical.Hi,TorusCanonical.derivative,d]
  rfl

include k g nz

theorem affinePulse (z : Torus) (f : Vec) (r : ℝ) (l : valid (order h) (P+r • U)) :
    ClockSlice.constraint (order h) B (P+r • U) z f =
      readout B (phaseData (order h) B P k) z f (current h B z (P+r • U)) := by
  rw [readPulse (h := h) l nz]
  exact frozen (funext fun y => fixedQ k g y r) (funext fun y => fixedScalar k g y r)
    (funext fun y => fixedP k g y r) B z f _

theorem fixedCurrent (z : Torus) : Still (fun r : ℝ => current h B z (P+r • U)) := by
  have a (y) : ContDiffAt ℝ ∞ (mixed B) (site h P y) := by
    obtain ⟨_,_,m⟩ := ClockLocal.splitAt h k y
    exact ClockLocal.smoothMixed m nz
  have l : HasDerivAt (fun r : ℝ => mixed B (site h (P+r • U) z)) 0 0 := fixedMixed k g z
  exact l.prodMk (hasDerivAt_pi.mpr fun i => spaceLaw a (fixedMixed k g) z i)

theorem fixedPulse (z : Torus) (f : Vec) :
    HasDerivAt (fun r : ℝ => ClockSlice.constraint (order h) B (P+r • U) z f) 0 0 := by
  have m := (fixedCurrent k g nz z).comp
    ((evaluated B (phaseData (order h) B P k) z f).differentiable (by simp) _)
  apply HasDerivAt.congr_of_eventuallyEq m
  have l := (ClockSpatial.affine P U).continuousAt
  filter_upwards [l.eventually ((ClockLocal.regular h).eventually_mem
    (show P + (0:ℝ) • U ∈ _ by simpa using k))] with r hr
  exact affinePulse k g nz z f r hr

end Gravity.ClockTranslation
