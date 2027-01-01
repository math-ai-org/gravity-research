module
public import Gravity.ClockDuhamel
public import Gravity.SpinMoments
public import Mathlib.Analysis.Fourier.Convolution

/-! Composition of row symbols. The two frequencies add inside one exponential.
The ordering of the spin operators is handled separately. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockSymbol
open SpinFourier SpinWave SpinLimit ClockDuhamel MeasureTheory Complex
open scoped Real FourierTransform

variable {ι E : Type} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def times (f g : Test ι) : Test ι :=
  SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) f g

theorem twice (f : Test ι) (x : Space ι) : (𝓕 (𝓕 f) : Test ι) x = f (-x) := by
  have h := congrArg (fun p : Test ι => p (-x))
    (FourierTransform.fourierInv_fourier_eq (F := Test ι) f)
  change (𝓕⁻ (𝓕 f) : Test ι) (-x) = _ at h
  rwa [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg, neg_neg,
    ← SchwartzMap.fourier_coe] at h

theorem fourierTimes (f g : Test ι) (x : Space ι) :
    (𝓕 (times f g) : Test ι) x = ∫ w, (𝓕 f) w * (𝓕 g) (x-w) := by
  let B := ContinuousLinearMap.mul ℂ ℂ
  have h : 𝓕 (times f g) = SchwartzMap.convolution B (𝓕 f) (𝓕 g) := by
    have hi : Function.Injective (fun f : Test ι => 𝓕 f) :=
      Function.LeftInverse.injective (g := fun f : Test ι => 𝓕⁻ f)
        (fun f => FourierTransform.fourierInv_fourier_eq f)
    apply hi
    dsimp only
    rw [SchwartzMap.fourier_convolution]
    ext1 y
    rw [twice, SchwartzMap.pairing_apply_apply, twice, twice]
    rfl
  rw [h, SchwartzMap.convolution_apply]
  rfl

def plane (O : ι → Op E) (w : Space ι) := NormedSpace.exp (wave O (freq w))

theorem planeBound {O : ι → Op E} (ho : ∀ i, IsSelfAdjoint (O i)) (w : Space ι) :
    ‖plane O w‖ ≤ 1 := by
  simpa [flow, plane] using contract (skew ho (freq w)) 1

theorem planeCont (O : ι → Op E) : Continuous (plane O) := by
  let +nondep : NormedAlgebra ℚ (Op E) := .restrictScalars ℚ ℝ (Op E)
  apply NormedSpace.exp_continuous.comp
  unfold wave freq
  fun_prop

omit [CompleteSpace E] in
theorem planeAdd (O : ι → Op E) (w v : Space ι) :
    plane O (w+v) = flow (wave O (freq w) + wave O (freq v)) 1 := by
  simp [plane, flow, wave, freq, mul_add, add_smul, Finset.sum_add_distrib]

abbrev Pair (ι : Type) := Space ι × Space ι

def coupled (O : ι → Op E) (f g : Test ι) (z : Pair ι) :=
  ((𝓕 f) z.1 * (𝓕 g) z.2) • plane O (z.1+z.2)

theorem finitePair {O : ι → Op E} (ho : ∀ i, IsSelfAdjoint (O i)) (f g : Test ι) :
    Integrable (coupled O f g) := by
  have hc : Continuous (coupled O f g) :=
    (((𝓕 f : Test ι).continuous.comp continuous_fst).mul
      ((𝓕 g : Test ι).continuous.comp continuous_snd)).smul
      ((planeCont O).comp (continuous_fst.add continuous_snd))
  refine ((𝓕 f : Test ι).integrable.mul_prod (𝓕 g : Test ι).integrable).mono
    hc.aestronglyMeasurable ?_
  filter_upwards with z
  rw [coupled, norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (planeBound ho _)

theorem compose {O : ι → Op E} (ho : ∀ i, IsSelfAdjoint (O i)) (f g : Test ι) :
    quantize O (times f g) = ∫ z, coupled O f g z := by
  let k (w x : Space ι) := coupled O f g (w,x-w)
  have hi : Integrable (Function.uncurry k) (volume.prod volume) :=
    (measurePreserving_prod_sub volume volume).integrable_comp_of_integrable (finitePair ho f g)
  change _ = ∫ z, coupled O f g z ∂volume.prod volume
  rw [integral_prod _ (finitePair ho f g)]
  have e (w : Space ι) :
      (∫ v, coupled O f g (w,v)) = ∫ x, k w x := by
    exact (integral_sub_right_eq_self (fun v => coupled O f g (w,v)) w).symm
  simp_rw [e]
  rw [integral_integral_swap hi, quantize]
  apply integral_congr_ae
  filter_upwards with x
  rw [kernel, fourierTimes]
  refine Eq.trans (integral_smul_const (fun w => (𝓕 f) w * (𝓕 g) (x-w)) (plane O x)).symm ?_
  apply integral_congr_ae
  filter_upwards with w
  simp only [k, coupled, add_sub_cancel, plane]

theorem commIntegral {O : ι → Op E} (ho : ∀ i, IsSelfAdjoint (O i)) (f g : Test ι) :
    let r := fun z : Pair ι => kernel O f z.1 * kernel O g z.2 - kernel O g z.2 * kernel O f z.1
    Integrable r ∧ (∫ z, r z) = quantize O f * quantize O g - quantize O g * quantize O f := by
  let B := ContinuousLinearMap.mul ℂ (Op E)
  have h := (finite ho f).mul_prod (finite ho g)
  have h' : Integrable (fun z : Pair ι => kernel O g z.2 * kernel O f z.1)
      (volume.prod volume) := ((finite ho g).mul_prod (finite ho f)).swap
  exact ⟨h.sub h', (integral_sub h h').trans
    (congrArg₂ (· - ·) (integral_prod_bilin B (finite ho f) (finite ho g))
      (integral_prod_bilin B.flip (finite ho f) (finite ho g)))⟩

variable [DecidableEq ι]

def axis (a : ι) : Space ι := EuclideanSpace.single a 1
def diff (f : Test ι) (a : ι) : Test ι := LineDeriv.lineDerivOp (axis a) f
def coord (a : ι) (f : Test ι) : Test ι :=
  SchwartzMap.smulLeftCLM ℂ (inner ℝ · (axis a)) f

theorem proj (w : Space ι) (a : ι) : inner ℝ w (axis a) = w a := by
  simp [axis, EuclideanSpace.inner_single_right]

theorem coordApply (a : ι) (f : Test ι) (w : Space ι) : coord a f w = w a • f w := by
  rw [coord, SchwartzMap.smulLeftCLM_apply_apply (by fun_prop), proj]

theorem diffApply (f : Test ι) (a : ι) (w : Space ι) :
    diff f a w = fderiv ℝ f w (axis a) := by
  rw [diff, SchwartzMap.lineDerivOp_apply, (f.differentiable _).lineDeriv_eq_fderiv]

theorem fourierDiff (f : Test ι) (a : ι) (w : Space ι) :
    (𝓕 (diff f a) : Test ι) w = I * (𝓕 f) w * ↑(freq w a) := by
  rw [diff, SchwartzMap.fourier_lineDerivOp_eq, smul_apply,
    SchwartzMap.smulLeftCLM_apply_apply (by fun_prop), proj, smul_eq_mul,
    ← Complex.coe_smul, smul_eq_mul, freq]
  push_cast
  ring

theorem fourierCoord (f : Test ι) (a : ι) (w : Space ι) :
    fderiv ℝ (𝓕 f : Test ι) w (axis a) =
      -(2 * π * I) * (𝓕 (coord a f) : Test ι) w := by
  rw [← diffApply, diff, SchwartzMap.lineDerivOp_fourier_eq, FourierTransform.fourier_smul,
    smul_apply, smul_eq_mul]
  rfl

end Gravity.ClockSymbol
