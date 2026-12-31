module
public import Gravity.SpinWave
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-! The Fourier integral for the finite generator and the decoded tests.
Mathlib uses frequency w in cycles, so ξ = 2πw in the paper's convention. -/
noncomputable section
@[expose] public section
namespace Gravity.SpinFourier
open SpinWave SpinLimit MeasureTheory Complex
open scoped Real FourierTransform ComplexConjugate

abbrev Space (ι : Type) := EuclideanSpace ℝ ι
abbrev Test (ι : Type) [Fintype ι] := SchwartzMap (Space ι) ℂ
variable {ι E : Type} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def freq (w : Space ι) (i : ι) := 2*π*w i
def point (x : ι → ℝ) : Space ι := WithLp.toLp 2 x
def direction (c : ι → ι → ι → ℝ) (x : ι → ℝ) (a : ι) : Space ι :=
  point fun p => ∑ b, c p a b * x b
def field (f : Test ι) (c : ι → ι → ι → ℝ) (x : ι → ℝ) (a : ι) :=
  (fderiv ℝ f (point x) (direction c x a)).re

def kernel (O : ι → Op E) (f : Test ι) (w : Space ι) :=
  (𝓕 f) w • NormedSpace.exp (wave O (freq w))

def quantize (O : ι → Op E) (f : Test ι) : Op E := ∫ w, kernel O f w

theorem invert (f : Test ι) (x : ι → ℝ) :
    (∫ w, (𝓕 f) w * scalar x (freq w)) = f (point x) := by
  have e := congrArg (fun p : Test ι => p (point x))
    (FourierTransform.fourierInv_fourier_eq (F := Test ι) f)
  change (𝓕⁻ (𝓕 f) : Test ι) (point x) = _ at e
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq] at e
  refine Eq.trans ?_ e
  apply integral_congr_ae
  filter_upwards with w
  rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, mul_comm, scalar]
  congr 2
  simp only [angle, point, freq, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, ← mul_assoc, Finset.mul_sum]
  simp [mul_comm, mul_left_comm, mul_assoc, Finset.mul_sum]

theorem symbolPair (c : ι → ι → ι → ℝ) (w : Space ι) (x : ι → ℝ) (a : ι) :
    symbol c (freq w) x a = 2*π*inner ℝ w (direction c x a) := by
  simp only [symbol, coeff, freq, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [direction, point, PiLp.inner_apply, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]

theorem derivativeMode (f : Test ι) (c : ι → ι → ι → ℝ) (x : ι → ℝ) (a : ι)
    (w : Space ι) :
    (𝓕 (LineDeriv.lineDerivOp (direction c x a) f) : Test ι) w =
      I * (𝓕 f) w * ↑(symbol c (freq w) x a) := by
  rw [SchwartzMap.fourier_lineDerivOp_eq, smul_apply,
    SchwartzMap.smulLeftCLM_apply_apply (by fun_prop), symbolPair, smul_eq_mul,
    ← Complex.coe_smul, smul_eq_mul]
  push_cast
  ring

theorem realDerivative (f : Test ι) (hf : ∀ y, conj (f y) = f y) (y d : Space ι) :
    ↑(fderiv ℝ f y d).re = fderiv ℝ f y d := by
  have eq : (conjCLE : ℂ → ℂ) ∘ f = f := funext fun t => hf t
  have hd := conjCLE.toContinuousLinearMap.hasFDerivAt.comp y (f.hasFDerivAt y)
  change HasFDerivAt ((conjCLE : ℂ → ℂ) ∘ f) _ y at hd
  rw [eq] at hd
  have e : conj (fderiv ℝ f y d) = fderiv ℝ f y d :=
    DFunLike.congr_fun (hd.unique (f.hasFDerivAt y)) d
  exact Complex.conj_eq_iff_re.mp e

theorem derivativeIntegral (f : Test ι) (hf : ∀ y, conj (f y) = f y)
    (c : ι → ι → ι → ℝ) (x : ι → ℝ) (a : ι) :
    (∫ w, (𝓕 (LineDeriv.lineDerivOp (direction c x a) f) : Test ι) w *
      scalar x (freq w)) = (field f c x a : ℂ) := by
  rw [invert, SchwartzMap.lineDerivOp_apply, field, realDerivative f hf,
    (f.differentiable _).lineDeriv_eq_fderiv]

theorem reflection (f : Test ι) (hf : ∀ y, conj (f y) = f y) (w : Space ι) :
    conj ((𝓕 f) w) = (𝓕 f) (-w) := by
  rw [SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq, ← integral_conj]
  apply integral_congr_ae
  filter_upwards with y
  simp [Circle.smul_def, Real.fourierChar_apply, ← Complex.exp_conj, hf, map_ofNat]

theorem hermitian {O : ι → Op E} (ho : ∀ i, IsSelfAdjoint (O i))
    (f : Test ι) (hf : ∀ y, conj (f y) = f y) : IsSelfAdjoint (quantize O f) := by
  have neg (w : Space ι) : wave O (freq (-w)) = -wave O (freq w) := by
    simp [wave, freq]
  let S : Op E ≃L[ℝ] Op E := starL ℝ
  change S (∫ w, kernel O f w) = ∫ w, kernel O f w
  rw [← S.integral_comp_comm, ← integral_neg_eq_self (kernel O f)]
  apply integral_congr_ae
  filter_upwards with w
  change star (kernel O f w) = _
  rw [kernel, star_smul, NormedSpace.star_exp, skew ho, Complex.star_def, reflection f hf,
    kernel, neg]

theorem finite {O : ι → Op E} (ho : ∀ i, IsSelfAdjoint (O i)) (f : Test ι) :
    Integrable (kernel O f) := by
  let +nondep : NormedAlgebra ℚ (Op E) := .restrictScalars ℚ ℝ (Op E)
  have hc : Continuous (kernel O f) := by
    apply (𝓕 f : Test ι).continuous.smul
    apply NormedSpace.exp_continuous.comp
    unfold wave freq
    fun_prop
  refine (𝓕 f : Test ι).integrable.mono hc.aestronglyMeasurable ?_
  filter_upwards with w
  rw [kernel, norm_smul]
  apply mul_le_of_le_one_right (norm_nonneg _)
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  simpa [flow] using (isometry (skew ho (freq w)) 1 v).le

theorem phaseFinite (f : Test ι) (x : ι → ℝ) :
    Integrable (fun w => (𝓕 f) w * scalar x (freq w)) := by
  have hc : Continuous (fun w => (𝓕 f) w * scalar x (freq w)) := by
    apply (𝓕 f : Test ι).continuous.mul
    unfold scalar angle freq
    fun_prop
  refine (𝓕 f : Test ι).integrable.mono hc.aestronglyMeasurable ?_
  filter_upwards with w
  rw [norm_mul, scalar, angle, norm_exp_ofReal_mul_I, mul_one]

theorem moment (f : Test ι) {p : Space ι → ℝ} (hp : p.HasTemperateGrowth) :
    Integrable (fun w => ‖(𝓕 f) w‖ * |p w|) := by
  have h := ((SchwartzMap.smulLeftCLM ℂ p (𝓕 f)).integrable (μ := volume)).norm
  simpa only [SchwartzMap.smulLeftCLM_apply_apply hp, norm_smul, Real.norm_eq_abs, mul_comm] using h

theorem freqGrowth (i : ι) : (fun w : Space ι => freq w i).HasTemperateGrowth := by
  change (fun w : Space ι => 2*π*(EuclideanSpace.proj (𝕜 := ℝ) i) w).HasTemperateGrowth
  fun_prop

theorem readFinite (f : Test ι) :
    Integrable (fun w => ‖(𝓕 f) w‖ * weight (freq w)) := by
  simp only [weight, Finset.mul_sum]
  exact integrable_finsetSum _ fun i _ => moment f (freqGrowth i)

theorem costFinite (f : Test ι) (c : ι → ι → ι → ℝ) (L : ℝ) (a : ι) :
    Integrable (fun w => ‖(𝓕 f) w‖ * cost c (freq w) L a) := by
  simp only [cost, Finset.sum_mul, Finset.mul_sum]
  apply integrable_finsetSum
  intro b _
  have hb : (fun w => coeff c (freq w) a b).HasTemperateGrowth :=
    Function.HasTemperateGrowth.sum fun i _ => (freqGrowth i).mul (by fun_prop)
  simp only [mul_add, mul_one]
  apply (moment f hb).add
  simp only [Finset.mul_sum, weight]
  apply integrable_finsetSum
  intro i _
  have h := (moment f (hb.mul (freqGrowth i))).mul_const L
  simpa only [Pi.mul_apply, abs_mul, mul_assoc, mul_comm, mul_left_comm] using h

def readCost (f : Test ι) := ∫ w, ‖(𝓕 f) w‖ * weight (freq w)
def driftCost (f : Test ι) (c : ι → ι → ι → ℝ) (L : ℝ) :=
  ∑ a, ∫ w, ‖(𝓕 f) w‖ * cost c (freq w) L a

theorem readNonneg (f : Test ι) : 0 ≤ readCost f := by
  unfold readCost weight
  apply integral_nonneg
  intro w
  positivity

theorem readBound {O : ι → Op E} (ho : ∀ i, IsSelfAdjoint (O i)) (f : Test ι)
    (x : ι → ℝ) (v : E) (B : Space ι → ℝ)
    (hi : Integrable (fun w => ‖(𝓕 f) w‖ * B w))
    (h : ∀ w, ‖NormedSpace.exp (wave O (freq w)) v - scalar x (freq w) • v‖ ≤ B w) :
    ‖quantize O f v - f (point x) • v‖ ≤ ∫ w, ‖(𝓕 f) w‖ * B w := by
  rw [quantize, ContinuousLinearMap.integral_apply (finite ho f), ← invert f x,
    ← integral_smul_const, ← integral_sub ((finite ho f).apply_continuousLinearMap v)
      ((phaseFinite f x).smul_const v)]
  refine norm_integral_le_of_norm_le hi ?_
  · filter_upwards with w
    change ‖(𝓕 f) w • NormedSpace.exp (wave O (freq w)) v -
      ((𝓕 f) w * scalar x (freq w)) • v‖ ≤ _
    rw [mul_smul, ← smul_sub, norm_smul]
    exact mul_le_mul_of_nonneg_left (h w) (norm_nonneg _)

theorem readout {O : ι → Op E} (ho : ∀ i, IsSelfAdjoint (O i)) (f : Test ι)
    (x : ι → ℝ) (v : E) :
    ‖quantize O f v - f (point x) • v‖ ≤ readCost f * ‖err O x v‖ := by
  have hi := (readFinite f).mul_const ‖err O x v‖
  rw [readCost, ← integral_mul_const]
  simp only [mul_assoc] at hi ⊢
  exact readBound ho f x v _ hi (fun w => waveError ho x (freq w) v)

theorem costNonneg (f : Test ι) (c : ι → ι → ι → ℝ) {L : ℝ} (hl : 0 ≤ L) (a : ι) :
    0 ≤ ∫ w, ‖(𝓕 f) w‖ * cost c (freq w) L a := by
  apply integral_nonneg
  intro w
  unfold cost weight
  positivity

theorem driftNonneg (f : Test ι) (c : ι → ι → ι → ℝ) {L : ℝ} (hl : 0 ≤ L) :
    0 ≤ driftCost f c L :=
  Finset.sum_nonneg fun a _ => costNonneg f c hl a

/-- The generator of Schrödinger evolution is -i times the Hamiltonian. -/
def generator (O : ι → Op E) (f : Test ι) (J : ℝ) : Op E :=
  -(I • J • quantize O f)

theorem generatorSkew {O : ι → Op E} (ho : ∀ i, IsSelfAdjoint (O i))
    (f : Test ι) (hf : ∀ y, conj (f y) = f y) (J : ℝ) :
    star (generator O f J) = -generator O f J := by
  have h : star (quantize O f) = quantize O f := hermitian ho f hf
  rw [generator, star_neg, star_smul, star_smul, h, star_trivial J, Complex.star_def, conj_I,
      neg_smul]

theorem driftBound {O : ι → Op E} {c : ι → ι → ι → ℝ} {J : ℝ}
    (ho : ∀ i, IsSelfAdjoint (O i))
    (f : Test ι) (hf : ∀ y, conj (f y) = f y)
    (x : ι → ℝ) (v : E) (a : ι) (B : Space ι → ℝ)
    (hi : Integrable (fun w => ‖(𝓕 f) w‖ * B w))
    (hmode : ∀ w, let ξ := freq w
      ‖J • (NormedSpace.exp (wave O ξ) (O a v) - O a (NormedSpace.exp (wave O ξ) v)) -
        scalar x ξ • (symbol c ξ x a • v)‖ ≤ B w) :
    ‖(O a * generator O f J - generator O f J * O a) v - field f c x a • v‖ ≤
      ∫ w, ‖(𝓕 f) w‖ * B w := by
  let g := LineDeriv.lineDerivOp (direction c x a) f
  have io := finite ho f
  have iv := io.apply_continuousLinearMap v
  have left := io.apply_continuousLinearMap (O a v)
  have right := (O a).integrable_comp iv
  have is := (phaseFinite g x).smul_const v
  have h : (O a * generator O f J - generator O f J * O a) v =
      I • J • (quantize O f (O a v) - O a (quantize O f v)) := by
    rw [generator, mul_neg, neg_mul, neg_sub_neg, smul_mul_assoc, smul_mul_assoc,
      mul_smul_comm, mul_smul_comm, ← smul_sub, ← smul_sub]
    rfl
  rw [h, quantize, ContinuousLinearMap.integral_apply io, ContinuousLinearMap.integral_apply io,
    ← (O a).integral_comp_comm iv, ← integral_sub left right, ← integral_smul, ← integral_smul,
    ← Complex.coe_smul, ← derivativeIntegral f hf c x a, ← integral_smul_const,
    ← integral_sub (by exact ((left.sub right).smul J).smul I) (by exact is)]
  refine norm_integral_le_of_norm_le hi ?_
  · filter_upwards with w
    let z := (𝓕 f) w
    let U := NormedSpace.exp (wave O (freq w))
    change ‖I • J • (z • U (O a v) - O a (z • U v)) -
      ((𝓕 (LineDeriv.lineDerivOp (direction c x a) f) : Test ι) w * scalar x (freq w)) • v‖ ≤ _
    rw [derivativeMode, map_smul, ← smul_sub, smul_comm J, ← mul_smul,
      mul_assoc (I * _), mul_smul (I * _), mul_comm (↑(symbol _ _ _ _) : ℂ), mul_smul (scalar _ _),
      Complex.coe_smul, ← smul_sub, norm_smul, norm_mul, norm_I, one_mul]
    exact mul_le_mul_of_nonneg_left (hmode w) (norm_nonneg _)

theorem drift {O : ι → Op E} {c : ι → ι → ι → ℝ} {J : ℝ}
    (ho : ∀ i, IsSelfAdjoint (O i)) (law : LieLaw O J c)
    (f : Test ι) (hf : ∀ y, conj (f y) = f y)
    (x : ι → ℝ) (v : E) {L : ℝ} (hl : 0 ≤ L)
    (op : ∀ b, ‖O b‖ ≤ L) (hx : ∀ b, |x b| ≤ L) (a : ι) :
    ‖(O a * generator O f J - generator O f J * O a) v - field f c x a • v‖ ≤
      driftCost f c L * ‖err O x v‖ := by
  have hi := (costFinite f c L a).mul_const ‖err O x v‖
  simp only [mul_assoc] at hi
  refine (driftBound ho f hf x v a _ hi
    (fun w => driftMode ho law x (freq w) v L op hx a)).trans ?_
  simp only [← mul_assoc, integral_mul_const]
  exact mul_le_mul_of_nonneg_right (Finset.single_le_sum
    (fun i _ => costNonneg f c hl i) (Finset.mem_univ a)) (norm_nonneg _)

end Gravity.SpinFourier
