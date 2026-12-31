module
public import Gravity.TorusRegularPath

/-! Lift a smooth spacetime field to the weighted positions used by
the spin preparation. Time and space derivatives are taken before
the Legendre transform. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusSpacetime
open TorusModes TorusFrame TorusContinuous TorusParseval TorusEncoding TorusChain
open TorusRegularPath TorusGenerator TorusGradient TorusTranslation Filter Set MeasureTheory
open TorusWave (Axis)
open ScalarLocalization (Patch)
open scoped ContDiff Topology

abbrev Field := ℝ → TorusContinuous.Fields
def shifted (X : Field) (p : SpaceTime) : TorusContinuous.Fields :=
  ⟨fun z => X p.1 (z + TorusShift.displacement p.2),by fun_prop⟩

def Smooth (I : Set ℝ) (X : Field) :=
  ∀ t ∈ I, ContDiffAt ℝ ∞ (shifted X) (t,0)

def expansion (X : Field) (t : ℝ) := encode (X t)
def state (s : ℕ) (X : Field) := TorusRegularPath.lift (s+1) (expansion X)
def speed (q : ℝ → H) (t : ℝ) := lower 1 (rate q t)

variable {I : Set ℝ} {X : Field} {s : ℕ} {t : ℝ}

theorem expand (h : Smooth I X) : TorusRegularPath.Smooth I (expansion X) := by
  have eq : orbit (expansion X) = encode ∘ shifted X := by
    funext p
    exact (shiftEncode p.2 (X p.1) (shifted X p) (fun _ => rfl)).symm
  intro r hr
  rw [eq]
  exact encode.contDiff.contDiffAt.comp _ (h r hr)

theorem smoothState (h : Smooth I X) (s : ℕ) :
    TorusRegularPath.Smooth I (state s X) := (expand h).lifted _

theorem smoothSpeed {q : ℝ → H} (h : TorusRegularPath.Smooth I q) :
    TorusRegularPath.Smooth I (speed q) := by
  have eq : orbit (speed q) = lower 1 ∘ orbit (rate q) := funext fun _ =>
    TorusProduct.rotateLower _ _ _
  intro r hr
  rw [eq]
  exact (lower 1).contDiff.contDiffAt.comp _ (h.direction (1,0) r hr)

theorem original (hs : 3 ≤ s) (h : Smooth I X) (ht : t ∈ I) :
    position hs (state s X t) = X t := by
  have e := recover (expand h) ht (s+1)
  have b : read (s+1) (state s X t) =ᵐ[volume48] X t := by
    rw [asZero,state,e]
    exact encoded _
  apply TorusContinuous.unique
  filter_upwards [positionRead hs (state s X t),b] with z a c
  exact a.trans c

theorem positionShift (hs : 3 ≤ s) (w : Patch) (q : H) (z : Torus) :
    position hs (rotate w q) z = position hs q (z + TorusShift.displacement w) := by
  change realize hs (lower 1 (rotate w q)) z = _
  rw [← TorusProduct.rotateLower,TorusProduct.shiftRealize]
  rfl

theorem shiftedState (hs : 3 ≤ s) (h : Smooth I X) (hI : IsOpen I) (ht : t ∈ I) :
    shifted X =ᶠ[𝓝 (t,0)] position hs ∘ orbit (state s X) := by
  filter_upwards [(show ContinuousAt Prod.fst (t,(0:Patch)) from continuousAt_fst)
    (hI.mem_nhds ht)] with p hp
  apply ContinuousMap.ext
  intro z
  rw [Function.comp_apply,orbit,positionShift,original hs h hp]
  rfl

theorem first (hs : 3 ≤ s) (h : Smooth I X) (hI : IsOpen I) (ht : t ∈ I) (a : SpaceTime) :
    fderiv ℝ (shifted X) (t,0) a = position hs (directional (state s X) a t) := by
  have d := (position hs).hasFDerivAt.comp (t,(0:Patch))
    (((smoothState h s) t ht).differentiableAt (by simp)).hasFDerivAt
  rw [(d.congr_of_eventuallyEq (shiftedState hs h hI ht)).fderiv]
  rfl


def jet (X : Field) (t : ℝ) (z : Torus) : TorusLocal.Point
  | none => fderiv ℝ (shifted X) (t,0) (1,0) z
  | some none => X t z
  | some (some i) => fderiv ℝ (shifted X) (t,0) (0,axis i) z

theorem gradientValue {q : ℝ → H} (h : TorusRegularPath.Smooth I q) (ht : t ∈ I) (i : Axis) :
    lower 1 (directional q (0,axis i) t) = gradient i (q t) := by
  refine lp.ext (funext fun j => ?_)
  rw [lower,applyMul,spatial h ht i j,TorusGradient.coeff,ratio]
  ring

theorem sampleValue (hs : 3 ≤ s) (h : Smooth I X) (hI : IsOpen I) (ht : t ∈ I)
    (z : Torus) : TorusLocal.sample hs (state s X t,speed (state s X) t) z = jet X t z := by
  funext i
  rcases i with (_|_|i)
  · rw [jet,first hs h hI ht]
    rfl
  · exact congrArg (fun f : TorusContinuous.Fields => f z) (original hs h ht)
  · rw [jet,first hs h hI ht,position,ContinuousLinearMap.comp_apply,
      gradientValue (smoothState h s) ht]
    rfl

def samples (hs : 3 ≤ s) (q : ℝ → H) (r : ℝ) :=
  TorusLocal.sample hs (q r,speed q r)

theorem rotateSample (hs : 3 ≤ s) (x v : H) (w : Patch) (z : Torus) :
    TorusLocal.sample hs (rotate w x,rotate w v) z =
      TorusLocal.sample hs (x,v) (z + TorusShift.displacement w) := by
  funext i
  rcases i with (_|_|i)
  · exact TorusProduct.shiftRealize hs w v z
  · exact positionShift hs w x z
  · change realize hs (gradient i (rotate w x)) z = _
    rw [← rotateGradient,TorusProduct.shiftRealize]
    rfl

theorem regular {q : ℝ → H} (hs : 3 ≤ s) (h : TorusRegularPath.Smooth I q) :
    TorusFamilies.Smooth I (samples hs q) := by
  have e : TorusFamilies.shifted (samples hs q) = fun p =>
      TorusLocal.sample hs (orbit q p,orbit (speed q) p) := by
    funext p
    exact ContinuousMap.ext fun z => (rotateSample hs _ _ _ z).symm
  intro r hr
  rw [e]
  exact (TorusLocal.sample hs).contDiff.contDiffAt.comp _ ((h r hr).prodMk (smoothSpeed h r hr))
end Gravity.TorusSpacetime
