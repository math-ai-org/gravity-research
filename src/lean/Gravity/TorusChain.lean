module
public import Gravity.TorusEncoding

/-! The chain rule for a local nonlinear response to the field.
Use the generator of translations to identify the weak derivative. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusChain
open TorusModes TorusFrame TorusGradient TorusContinuous TorusParseval
open TorusWave (Axis)
open TorusEncoding TorusGenerator TorusFlux TorusComposition MeasureTheory
open scoped ContDiff

variable {s k : ℕ} {q : H} {f : Components → Components}

def position (hs : 3 ≤ s) : H →L[ℝ] Fields := (realize hs).comp (lower 1)

theorem positionRead (hs : 3 ≤ s) (q : H) : ∀ᵐ z ∂volume48, position hs q z = read (s+1) q z := by
  rw [← TorusProduct.readLower]
  exact represents hs (lower 1 q)

def Regular (hs : 3 ≤ s) (f : Components → Components) (q : H) :=
  ∀ z, ContDiffAt ℝ ∞ f (position hs q z)

theorem shift (hs : 3 ≤ s) (h : Regular hs f q) (i : Axis) (r : ℝ) :
    encode (compose f (realize hs (path i (lower 1 q) r))) =
      path i (encode (compose f (position hs q))) r := by
  apply shiftEncode
  have a (z : Torus) : realize hs (path i (lower 1 q) r) z =
      position hs q (z + TorusShift.displacement (r • axis i)) :=
    TorusProduct.shiftRealize hs _ _ _
  have c (z : Torus) : ContinuousAt f (realize hs (path i (lower 1 q) r) z) :=
    by rw [a]; exact (h _).continuousAt
  intro z
  rw [value c,value (fun z => (h z).continuousAt),a]

theorem chain (hs : 3 ≤ s) (h : Regular hs f q) (i : Axis) :
    Derivative i (encode (compose f (position hs q)))
      (encode (applyField (compose (fderiv ℝ f) (position hs q)) (realize hs (gradient i q)))) := by
  have d := (realize hs).hasFDerivAt.comp_hasDerivAt 0
    (TorusGenerator.derivative.mp (TorusBessel.derive i q))
  have g := TorusComposition.derivative (x := position hs q) (f := f)
    (fun z => (h z).of_le (by simp))
  have e : position hs q = (realize hs ∘ path i (lower 1 q)) 0 := by
    simp [position,path,TorusShift.rotateZero]
  rw [e] at g
  have u := encode.hasFDerivAt.comp_hasDerivAt 0 (g.comp_hasDerivAt 0 d)
  rw [← e] at u
  change HasDerivAt (fun r => encode (compose f (realize hs (path i (lower 1 q) r)))) _ 0 at u
  rw [funext (shift hs h i)] at u
  exact TorusGenerator.derivative.mpr u

theorem raiseOrder (hs : 3 ≤ s) (h : Regular hs f q) (x : H) (d : Axis → H)
    (hx : ∀ᵐ z ∂volume48, read k x z = f (position hs q z))
    (hd : ∀ i, ∀ᵐ z ∂volume48, read k (d i) z =
      fderiv ℝ f (position hs q z) (read s (gradient i q) z)) :
    ∀ᵐ z ∂volume48, read (k+1) (TorusProduct.restore x d) z = f (position hs q z) := by
  have cx : lower k x = encode (compose f (position hs q)) := by
    apply encodedHigher
    filter_upwards [hx] with z a
    rw [a,value (fun y => (h y).continuousAt)]
  have cd (i : Axis) : lower k (d i) =
      encode (applyField (compose (fderiv ℝ f) (position hs q)) (realize hs (gradient i q))) := by
    apply encodedHigher
    filter_upwards [hd i,represents hs (gradient i q)] with z a b
    change read k (d i) z = compose (fderiv ℝ f) (position hs q) z (field s (gradient i q) z)
    rw [a,b,value (fun y => (h y).continuousAt_fderiv (by simp))]
  have g (i : Axis) : Derivative i x (d i) := by
    apply TorusProduct.unweight k
    rw [cx,cd]
    exact chain hs h i
  rw [← TorusProduct.readLower,(TorusProduct.recover x d g).1]
  exact hx

end Gravity.TorusChain
