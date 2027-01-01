module
public import Gravity.TorusPulse

/-! Real periodic probes. At each point the gradients of three
translated characters form a coordinate basis up to a fixed factor. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusCharacters
open TorusProfiles TorusParseval TorusModes TorusGenerator UnitAddTorus
open TorusWave (Axis)
open ScalarLocalization (Patch)
open scoped Real ContDiff ComplexConjugate

def real (k : K) : Profile := ⟨fun z => (mFourier k z).re,by fun_prop⟩
def imag (k : K) : Profile := ⟨fun z => (mFourier k z).im,by fun_prop⟩

def phase (k : K) (w : Patch) := ∑ i, 2 * π * w i * (k i : ℝ)

theorem smooth (k : K) : ContDiff ℝ ∞ (phase k) := by
  unfold phase
  fun_prop

theorem wave (k : K) (z : Torus) (w : Patch) :
    mFourier k (z + TorusShift.displacement w) =
      mFourier k z * Complex.exp ((phase k w : ℂ) * Complex.I) := by
  rw [TorusShift.translateCharacter,TorusShift.character _ _ 0]
  rfl

theorem realTest (k : K) : Test (real k) := by
  have e : translate (real k) =
      fun w => Real.cos (phase k w) • real k - Real.sin (phase k w) • imag k := by
    funext w
    apply ContinuousMap.ext
    intro z
    change (mFourier k (z + TorusShift.displacement w)).re =
      Real.cos (phase k w) * (mFourier k z).re - Real.sin (phase k w) * (mFourier k z).im
    rw [wave,Complex.mul_re,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
    ring
  rw [Test,e]
  exact (((smooth k).cos.smul contDiff_const).sub ((smooth k).sin.smul contDiff_const)).contDiffAt

theorem imagTest (k : K) : Test (imag k) := by
  have e : translate (imag k) =
      fun w => Real.sin (phase k w) • real k + Real.cos (phase k w) • imag k := by
    funext w
    apply ContinuousMap.ext
    intro z
    change (mFourier k (z + TorusShift.displacement w)).im =
      Real.sin (phase k w) * (mFourier k z).re + Real.cos (phase k w) * (mFourier k z).im
    rw [wave,Complex.mul_im,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
    ring
  rw [Test,e]
  exact (((smooth k).sin.smul contDiff_const).add ((smooth k).cos.smul contDiff_const)).contDiffAt

def mode (i : Axis) : K := Pi.single i 1
def probe (i : Axis) (z : Torus) : Profile :=
  real (mode i) z • imag (mode i) - imag (mode i) z • real (mode i)

theorem test (i : Axis) (z : Torus) : Test (probe i z) := by
  have e : translate (probe i z) = fun w => real (mode i) z • translate (imag (mode i)) w -
      imag (mode i) z • translate (real (mode i)) w := rfl
  rw [Test,e]
  exact ((contDiffAt_const (c := real (mode i) z)).smul (imagTest _)).sub
    ((contDiffAt_const (c := imag (mode i) z)).smul (realTest _))

theorem probeValue (i : Axis) (z : Torus) (w : Patch) :
    probe i z (z + TorusShift.displacement w) = Real.sin (2 * π * w i) := by
  have a : phase (mode i) w = 2 * π * w i := by simp [phase,mode,Pi.single_apply]
  have b : conj (mFourier (mode i) z) * mFourier (mode i) z = 1 := by
    rw [← mFourier_neg,← mFourier_add,neg_add_cancel,mFourier_zero]
    rfl
  have e := wave (mode i) z w
  rw [a] at e
  have c := congrArg Complex.im (congrArg (fun v => conj (mFourier (mode i) z) * v) e)
  simp only [← mul_assoc,b,one_mul,Complex.exp_ofReal_mul_I_im,Complex.mul_im,
    Complex.conj_re,Complex.conj_im,neg_mul,← sub_eq_add_neg] at c
  exact c

theorem coordinate (i j : Axis) (z : Torus) :
    grad (probe i z) z j = if i = j then 2 * π / 48 else 0 := by
  have h := atPoint (test i z) z j
  simp only [probeValue,PiLp.smul_apply,smul_eq_mul] at h
  have d := (((hasDerivAt_id' (0:ℝ)).mul_const (axis j i)).const_mul (2 * π)).sin
  have b := h.unique d
  rw [b]
  simp [axis]
  split <;> ring


open MeasureTheory

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

theorem separateWaves {f : Torus → ℝ} (c : Continuous f)
    (h : ∀ k, (∫ z, real k z * f z ∂volume48) = 0 ∧
      (∫ z, imag k z * f z ∂volume48) = 0) : ∀ z, f z = 0 := by
  let w : C(Torus,ℂ) := ⟨fun z => (f z : ℂ),by fun_prop⟩
  have van (k : K) : (∫ z, mFourier k z * (f z : ℂ)) = 0 := by
    have d : Continuous (fun z => mFourier k z * (f z : ℂ)) := by fun_prop
    have e := d.integrable_of_hasCompactSupport (μ := volume) (HasCompactSupport.of_compactSpace _)
    apply Complex.ext
    · have a := integral_re e
      simp only [RCLike.re_to_complex,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
        mul_zero,sub_zero] at a
      exact a.symm.trans (h k).1
    · have a := integral_im e
      simp only [RCLike.im_to_complex,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
        mul_zero,zero_add] at a
      exact a.symm.trans (h k).2
  have eq : w = 0 := by
    apply ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) volume
    apply mFourierBasis.repr.injective
    rw [map_zero,map_zero]
    refine lp.ext (funext fun k => ?_)
    rw [mFourierBasis_repr,mFourierCoeff]
    change _ = (0 : ℂ)
    refine Eq.trans ?_ (van (-k))
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) volume w] with z hz
    rw [hz]
    rfl
  intro z
  exact Complex.ofReal_eq_zero.mp (congrArg (fun g : C(Torus,ℂ) => g z) eq)

theorem separate {f : Torus → ℝ} (c : Continuous f)
    (h : ∀ g, Test g → ∫ z, g z * f z ∂volume48 = 0) : ∀ z, f z = 0 :=
  separateWaves c fun k => ⟨h _ (realTest k),h _ (imagTest k)⟩

end Gravity.TorusCharacters
