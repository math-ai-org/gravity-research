module
public import Gravity.ClockFixedPulse

/-! The Hamiltonian vector of the measured clock is vertical at its
insertion slice. Only the phase derivative at zero is used, so this
also applies to a first-order spacetime variation. -/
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
open TorusCauchyLimit (coupling nonzero)
open TorusDynamical (lift)
open TorusSpacetime (Field)
variable {X : Field} {T : Slab} {t c : ℝ}

theorem differentiable (k : valid (order h) P) (nz : B ≠ 0) (z : Torus) (f : Vec) :
    DifferentiableAt ℝ (fun Y => ClockSlice.constraint (order h) B Y z f) P := by
  let L := (ContinuousMap.evalCLM ℝ z : C(Torus,ClockLocal.Jet) →L[ℝ] ClockLocal.Jet).comp (jet h)
  obtain ⟨_,_,m⟩ := ClockLocal.splitAt h k z
  have d := ClockLocal.smoothConstraint (y := jet h P z) nz m f
  apply ((d.differentiableAt (by simp)).comp (f := L) P L.differentiableAt).congr_of_eventuallyEq
  exact ((ClockLocal.regular h).eventually_mem k).mono fun _ a =>
    ClockLocal.constraintValue h nz a z f

theorem constant (k : valid (order h) P) (g : Generates h B P U j) (nz : B ≠ 0)
    (z : Torus) (f : Vec) :
    fderiv ℝ (fun Y => ClockSlice.constraint (order h) B Y z f) P U = 0 :=
  ((differentiable (h := h) k nz z f).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (ClockSpatial.affine P U) (by simp)).unique (fixedPulse k g nz z f)

theorem insertion (hg : c ≠ 0) (v : ClockProbe.Variation h c T X) (ht : t ∈ T.closed)
    (a : Generates h (coupling c) (lift (coupling c) h X t) (v.phase t) j) :
    ClockSlice.silent h (coupling c) v.family t := by
  let Y := fun r => lift (coupling c) h (v.family r) t
  have g : Generates h (coupling c) (Y 0) (v.phase t) j := by
    unfold Y; rw [v.tangent.origin]; exact a
  have k : valid (order h) (Y 0) := (ClockLocal.nearLift v ht _).self_of_nhds
  have d : HasDerivAt Y (v.phase t) 0 := v.differential t ht
  constructor
  · intro z f
    obtain ⟨_,_,m⟩ := ClockLocal.splitAt h k z
    let L := (ContinuousMap.evalCLM ℝ z : C(Torus,Point) →L[ℝ] Point).comp (site h)
    have l : HasDerivAt (fun r => site h (Y r) z) (site h (v.phase t) z) 0 :=
      L.hasFDerivAt.comp_hasDerivAt 0 d
    have r := ((ClockLocal.smoothClock m (coupling c) f).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt 0 l
    rw [fixedClock k g z f] at r
    exact r
  intro z f
  have r := (differentiable (h := h) k (nonzero hg) z f).hasFDerivAt.comp_hasDerivAt 0 d
  rw [constant k g (nonzero hg) z f] at r
  exact r

end Gravity.ClockTranslation
