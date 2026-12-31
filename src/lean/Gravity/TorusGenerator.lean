module
public import Gravity.TorusOrbit

/-! The infinitesimal generator of translation in physical units.
Integrate the candidate derivative in the Hilbert space and identify
each coordinate. No operator norm derivative of translation is used. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusGenerator
open TorusModes TorusGradient TorusTranslation TorusWave TorusFlux ScalarLocalization
open MeasureTheory

def axis (i : Axis) : Patch := WithLp.toLp 2 (fun j => if j = i then 1/48 else 0)
def path (i : Axis) (u : H) (r : ℝ) := rotate (r • axis i) u

theorem angle (i : Axis) (j : Label) (r : ℝ) :
    phase (r • axis i) j = Complex.exp (↑(r * component i j) * Complex.I) := by
  unfold phase SpinWave.scalar SpinWave.angle
  congr 3
  rw [Finset.sum_eq_single i]
  · simp [SpinFourier.freq,axis,component,unit]
    ring
  · intro a _ ha
    simp [SpinFourier.freq,axis,ha]
  · simp

theorem coordinate (i : Axis) (u : H) (j : Label) (r : ℝ) :
    HasDerivAt (fun s => path i u s j)
      (-Real.sin (r * component i j) * component i j * u j +
      Real.cos (r * component i j) * component i j * u (reverse j)) r := by
  have d : HasDerivAt (fun s : ℝ => s * component i j) (component i j) r := by
    simpa using (hasDerivAt_id' r).mul_const (component i j)
  simp only [path,TorusTranslation.value,angle,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
  exact (d.cos.mul_const _).add (d.sin.mul_const _)

theorem coordinateDerivative {i : Axis} {u v : H} (h : Derivative i u v) (j : Label) (r : ℝ) :
    HasDerivAt (fun s => path i u s j) (path i v r j) r := by
  apply (coordinate i u j r).congr_deriv
  have opp : component i (reverse j) = -component i j := by simp [component,reflect]
  rw [path,TorusTranslation.value,angle,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,h,h,opp,
    show reverse (reverse j) = j by change (- -j.1,j.2) = j; simp]
  ring

theorem continuous (i : Axis) (u : H) : Continuous (path i u) :=
  (contRotate u).comp (continuous_id.smul continuous_const)

theorem integrate {i : Axis} {u v : H} (h : Derivative i u v) (r : ℝ) :
    ∫ s in (0:ℝ)..r, path i v s = path i u r - path i u 0 := by
  refine lp.ext (funext fun j => ?_)
  let L := lp.evalCLM ℝ (fun _ : Label => ℝ) 2 j
  change L (∫ s in (0:ℝ)..r, path i v s) = L (path i u r - path i u 0)
  rw [← L.intervalIntegral_comp_comm ((continuous i v).intervalIntegrable _ _),map_sub]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s => L (path i u s)) (fun s _ => coordinateDerivative h j s)
    ((L.continuous.comp (continuous i v)).intervalIntegrable _ _)

theorem derivative {i : Axis} {u v : H} :
    Derivative i u v ↔ HasDerivAt (path i u) v 0 := by
  constructor
  · intro h
    have c := continuous i v
    have a := intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 0)
      c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt
    have e : (fun r => (∫ s in (0:ℝ)..r, path i v s) + path i u 0) = path i u :=
      funext fun r => by rw [integrate h,sub_add_cancel]
    have b := a.add_const (path i u 0)
    rwa [e,show path i v 0 = v by rw [path,zero_smul,TorusShift.rotateZero]] at b
  · intro h j
    let L := lp.evalCLM ℝ (fun _ : Label => ℝ) 2 j
    have e := (L.hasFDerivAt.comp_hasDerivAt 0 h).unique (coordinate i u j 0)
    change L v = _
    simpa only [zero_mul,Real.sin_zero,Real.cos_zero,neg_zero,one_mul,zero_add] using e


open TorusOrbit
open scoped ContDiff

def diff {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Moves X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Moves Y] (i : Axis) (A : X →L[ℝ] Y) :=
  fderiv ℝ (fun w => turn w A) 0 (axis i)

theorem product {i : Axis} {u v : H} {A : H →L[ℝ] H}
    (ha : DifferentiableAt ℝ (fun w => turn w A) 0) (h : Derivative i u v) :
    Derivative i (A u) (A v + diff i A u) := by
  apply derivative.mpr
  have line : HasDerivAt (fun s : ℝ => s • axis i) (axis i) 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const (axis i)
  have d : HasDerivAt (fun s : ℝ => turn (s • axis i) A) (diff i A) 0 := by
    have e := ha.hasFDerivAt
    exact (show HasFDerivAt (fun w => turn w A) (fderiv ℝ (fun w => turn w A) 0)
      ((0:ℝ) • axis i) by simpa using e).comp_hasDerivAt _ line
  have e := d.clm_apply (derivative.mp h)
  have eq : (fun r => turn (r • axis i) A (path i u r)) = path i (A u) := by
    funext r
    change rotate _ (A (rotate _ (rotate _ u))) = _
    rw [TorusShift.rotateAdd,neg_add_cancel,TorusShift.rotateZero]
    rfl
  rw [eq,zero_smul,atZero,show path i u 0 = u by rw [path,zero_smul,TorusShift.rotateZero]] at e
  rwa [add_comm (A v)]

end Gravity.TorusGenerator
