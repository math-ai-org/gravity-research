module
public import Gravity.ClockWeight
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! The coordinate multiplier in the row bracket. Differentiating the full
exponential differs from right multiplication by a controlled commutator. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockSymbol
open SpinFourier SpinWave SpinLimit ClockDuhamel MeasureTheory Complex
open scoped Real FourierTransform

variable {ι E : Type} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open Filter Topology SpinMoments

theorem planeC1 (O : ι → Op E) : ContDiff ℝ 1 (plane O) := by
  have he : ContDiff ℝ 1 (NormedSpace.exp : Op E → Op E) :=
    AnalyticOnNhd.contDiff (fun x _ => NormedSpace.exp_analytic x)
  apply he.comp
  change ContDiff ℝ 1 fun w : Space ι =>
    ∑ i, (2*π*(EuclideanSpace.proj (𝕜 := ℝ) i) w) • I • O i
  fun_prop

omit [CompleteSpace E] in
theorem stretch (O : ι → Op E) (t : ℝ) (v : Space ι) :
    wave O (freq (t • v)) = t • wave O (freq v) := by
  simp only [wave, freq, PiLp.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_left_comm]

theorem derivative {O : ι → Op E} (ho : ∀ i, IsSelfAdjoint (O i)) (w v : Space ι) :
    let A := wave O (freq w)
    let B := wave O (freq v)
    ‖fderiv ℝ (plane O) w v - plane O w * B‖ ≤ ‖A*B-B*A‖ / 2 := by
  intro A B
  have d : HasDerivAt (fun t : ℝ => plane O (w + t • v)) (fderiv ℝ (plane O) w v) 0 :=
    (((planeC1 O).differentiable one_ne_zero w).hasFDerivAt.hasLineDerivAt v)
  have h := (d.sub ((right B 0).const_mul (plane O w))).tendsto_slope_zero_right.norm
  have id : flow B 0 = 1 := by simp [flow]
  simp only [Pi.sub_apply, zero_add, zero_smul, add_zero, id, one_mul, mul_one,
    sub_self, sub_zero] at h
  apply le_of_tendsto h
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : 0 < t := ht
  have hb : star (t • B) = -(t • B) := by
    rw [star_smul, star_trivial, show star B = -B from skew ho _, smul_neg]
  have p := product (skew ho (freq w)) hb zero_le_one
  rw [one_pow, one_mul, mul_smul_comm, smul_mul_assoc, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_pos hp] at p
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hp, inv_mul_le_iff₀ hp, norm_sub_rev,
    planeAdd, stretch]
  simpa only [flow, one_smul, plane, mul_div_assoc] using p

variable [DecidableEq ι]

omit [CompleteSpace E] in
theorem axisWave (O : ι → Op E) (a : ι) :
    wave O (freq (axis a)) = (2 * π) • I • O a := by
  simp [wave, freq, axis, mul_ite, ite_smul]

theorem scaledDerivative {O : ι → Op E} {c : ι → ι → ι → ℝ} {J L : ℝ}
    (ho : ∀ i, IsSelfAdjoint (O i)) (law : LieLaw O J c) (op : ∀ i, ‖O i‖ ≤ L)
    (hj : 0 < J) (w : Space ι) (a : ι) :
    J * ‖fderiv ℝ (plane O) w (axis a) - plane O w * ((2*π) • I • O a)‖ ≤
      radius w * (radius (axis a) * size c * L / 2) := by
  rw [← axisWave]
  have t := waveBound op (pairFreq c (freq w) (freq (axis a)))
  rw [← rowLie law, norm_smul, Real.norm_eq_abs, abs_of_pos hj] at t
  have b := t.trans (mul_le_mul_of_nonneg_right (pairWeight c (frequency w) (frequency (axis a)))
    ((norm_nonneg _).trans (op a)))
  apply (mul_le_mul_of_nonneg_left (derivative ho w (axis a)) hj.le).trans
  rw [← mul_div_assoc]
  exact (div_le_div_of_nonneg_right b (by norm_num : (0:ℝ) ≤ 2)).trans (le_of_eq (by ring))

theorem rightIntegral {α : Type} [MeasurableSpace α] {μ : Measure α} {F : α → Op E}
    (h : Integrable F μ) (B : Op E) :
    Integrable (fun w => F w * B) μ ∧ (∫ w, F w * B ∂μ) = (∫ w, F w ∂μ) * B :=
  let R := (ContinuousLinearMap.mul ℂ (Op E)).flip B
  ⟨R.integrable_comp h, R.integral_comp_comm h⟩

theorem integrateDerivative {O : ι → Op E} (ho : ∀ i, IsSelfAdjoint (O i))
    (f : Test ι) (a : ι) (hi : Integrable (fun w =>
      (𝓕 f) w • fderiv ℝ (plane O) w (axis a))) :
    (∫ w, (𝓕 f) w • fderiv ℝ (plane O) w (axis a)) = (2*π*I) • quantize O (coord a f) := by
  have h (w : Space ι) : fderiv ℝ (𝓕 f : Test ι) w (axis a) • plane O w =
      -(2*π*I) • kernel O (coord a f) w := by
    rw [fourierCoord, mul_smul]
    rfl
  have hf : Integrable (fun w => fderiv ℝ (𝓕 f : Test ι) w (axis a) • plane O w) := by
    simp_rw [h]
    exact (SpinFourier.finite ho (coord a f)).smul (-(2*π*I))
  rw [integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable hf hi
    (SpinFourier.finite ho f) (fun w _ => (𝓕 f : Test ι).differentiable w)
    (fun w _ => (planeC1 O).differentiable one_ne_zero w)]
  simp_rw [h, integral_smul, neg_smul, neg_neg]
  rfl

def coordCost (c : ι → ι → ι → ℝ) (L : ℝ) (a : ι) (f : Test ι) :=
  mass f 1 * (radius (axis a) * size c * L / 2) / (2 * π)

/-- Symmetric insertion of a coordinate and right ordering differ by O(1/J).
Only the spin algebra and the uniform bound on its generators enter the cost. -/
theorem position {O : ι → Op E} {c : ι → ι → ι → ℝ} {J L : ℝ}
    (ho : ∀ i, IsSelfAdjoint (O i)) (law : LieLaw O J c) (op : ∀ i, ‖O i‖ ≤ L)
    (hj : 0 < J) (a : ι) (f : Test ι) :
    J * ‖quantize O (coord a f) - quantize O f * O a‖ ≤ coordCost c L a f := by
  let B := (2*π) • I • O a
  let K := radius (axis a) * size c * L / 2
  let F (w : Space ι) := (𝓕 f) w • (fderiv ℝ (plane O) w (axis a) - plane O w * B)
  have hc : Continuous F := by
    have hd := (planeC1 O).continuous_fderiv one_ne_zero
    exact (𝓕 f : Test ι).continuous.smul
      ((hd.clm_apply continuous_const).sub ((planeCont O).mul continuous_const))
  have major (w : Space ι) : ‖F w‖ ≤ ‖(𝓕 f) w‖ * radius w ^ 1 * (K/J) := by
    unfold F
    rw [norm_smul, pow_one, mul_assoc, ← mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀' hj).mpr (scaledDerivative ho law op hj w a))
      (norm_nonneg _)
  have hm := (SpinMoments.finite f 1).mul_const (K/J)
  have hi : Integrable F := hm.mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall major)
  have t := norm_integral_le_of_norm_le hm (Filter.Eventually.of_forall major)
  have r := rightIntegral (SpinFourier.finite ho f) B
  have e (w : Space ι) : F w + kernel O f w * B = (𝓕 f) w • fderiv ℝ (plane O) w (axis a) := by
    simp [F, kernel, plane, smul_sub]
  have d : Integrable (fun w => (𝓕 f) w • fderiv ℝ (plane O) w (axis a)) := by
    simp_rw [← e]
    exact hi.add r.1
  have eq := integrateDerivative ho f a d
  simp_rw [← e] at eq
  rw [integral_add hi r.1, r.2] at eq
  have id : (∫ w, kernel O f w) * B = (2*π*I) • (quantize O f * O a) := by
    rw [show (2*π*I:ℂ) = (↑(2*π:ℝ):ℂ)*I by push_cast; rfl, mul_smul, Complex.coe_smul]
    unfold B
    rw [mul_smul_comm, mul_smul_comm]
    rfl
  rw [id] at eq
  rw [integral_mul_const, eq_sub_of_add_eq eq, ← smul_sub, norm_smul, norm_mul, norm_I, mul_one,
    norm_mul, norm_ofNat, norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos] at t
  rw [coordCost, le_div_iff₀ (by positivity)]
  rw [← mul_div_assoc] at t
  have ht := (le_div_iff₀ hj).mp t
  convert ht using 1
  ring
  simp [mass, K]

end Gravity.ClockSymbol
