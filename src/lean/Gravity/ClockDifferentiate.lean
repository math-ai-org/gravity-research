module
public import Gravity.ClockCommutator
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Differentiating the quantization of a path of symbols. A local majorant
comes from two Schwartz seminorms of the velocity and of its Fourier transform. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockSymbol
open SpinFourier SpinWave SpinLimit ClockDuhamel MeasureTheory Complex
open scoped Real FourierTransform

variable {ι E : Type} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open Filter Topology Measure

theorem weightedMajorant {P : Type} [TopologicalSpace P] (k : ℕ)
    {G : P → Test ι} {t : P} (h : ContinuousAt G t) :
    ∃ b : Space ι → ℝ, Integrable b ∧ ∀ᶠ s in 𝓝 t, ∀ w, ‖w‖ ^ k * ‖G s w‖ ≤ b w := by
  let μ : Measure (Space ι) := volume
  let n := μ.integrablePower
  let r (k : ℕ) := SchwartzMap.seminorm ℝ k 0 (G t) + 1
  have near (k : ℕ) : ∀ᶠ s in 𝓝 t, SchwartzMap.seminorm ℝ k 0 (G s) ≤ r k :=
    ((SchwartzMap.continuous_seminorm (𝕜 := ℝ) k 0).continuousAt.comp h).eventually
      (ge_mem_nhds (lt_add_one _))
  refine ⟨_, (integrable_pow_neg_integrablePower μ).const_mul (2 ^ n * (r 0 + r (k+n))), ?_⟩
  filter_upwards [near 0, near (k+n)] with s h0 hn w
  have h1 := (SchwartzMap.norm_le_seminorm ℝ (G s) w).trans h0
  have h2 : ‖w‖ ^ (k+n) * ‖G s w‖ ≤ r (k+n) := by
    simpa using (SchwartzMap.le_seminorm ℝ (k+n) 0 (G s) w).trans hn
  exact pow_mul_le_of_le_of_pow_mul_le (norm_nonneg _) (norm_nonneg _) h1 h2

theorem majorant {G : ℝ → Test ι} {t : ℝ} (h : ContinuousAt G t) :
    ∃ b : Space ι → ℝ, Integrable b ∧ ∀ᶠ s in 𝓝 t, ∀ w, ‖G s w‖ ≤ b w := by
  simpa only [pow_zero, one_mul] using weightedMajorant 0 h

theorem fourierDeriv {F G : ℝ → Test ι} (h : Continuous G)
    (d : ∀ t w, HasDerivAt (fun s => F s w) (G t w) t) (t : ℝ) (w : Space ι) :
    HasDerivAt (fun s => (𝓕 (F s) : Test ι) w) ((𝓕 (G t) : Test ι) w) t := by
  obtain ⟨b,hb,near⟩ := majorant (h.continuousAt (x := t))
  let l (v : Space ι) : ℂ := Real.fourierChar (-inner ℝ v w)
  have norml (v : Space ι) : ‖l v‖ = 1 := Circle.norm_coe _
  have int (f : Test ι) : Integrable (fun v => l v * f v) := by
    have hc : Continuous l := by unfold l; fun_prop
    refine f.integrable.mono (hc.mul f.continuous).aestronglyMeasurable ?_
    filter_upwards with v
    rw [norm_mul, norml, one_mul]
  have rep (f : Test ι) : (𝓕 f : Test ι) w = ∫ v, l v * f v := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq]
    simp [l, Circle.smul_def]
  simp_rw [rep]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s v => l v * F s v) (F' := fun s v => l v * G s v)
    (show {s | ∀ v, ‖G s v‖ ≤ b v} ∈ 𝓝 t from near)
    (Eventually.of_forall fun s => (int (F s)).aestronglyMeasurable) (int (F t))
    (int (G t)).aestronglyMeasurable ?_ hb ?_).2
  · filter_upwards with v s hs
    rw [norm_mul, norml, one_mul]
    exact hs v
  · filter_upwards with v s _
    exact (d s v).const_mul _

theorem quantizeDeriv {O : ι → Op E} (ho : ∀ i, IsSelfAdjoint (O i))
    {F G : ℝ → Test ι} (h : Continuous G)
    (d : ∀ t w, HasDerivAt (fun s => F s w) (G t w) t) (t : ℝ) :
    HasDerivAt (fun s => quantize O (F s)) (quantize O (G t)) t := by
  have hc : Continuous (fun s => (𝓕 (G s) : Test ι)) :=
    (SchwartzMap.fourierTransformCLM ℂ).continuous.comp h
  obtain ⟨b,hb,near⟩ := majorant (hc.continuousAt (x := t))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s => kernel O (F s)) (F' := fun s => kernel O (G s))
    (show {s | ∀ v, ‖(𝓕 (G s) : Test ι) v‖ ≤ b v} ∈ 𝓝 t from near)
    (Eventually.of_forall fun s => (finite ho (F s)).aestronglyMeasurable) (finite ho (F t))
    (finite ho (G t)).aestronglyMeasurable ?_ hb ?_).2
  · filter_upwards with v s hs
    rw [kernel, norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (planeBound ho v)).trans (hs v)
  · filter_upwards with v s _
    exact (fourierDeriv h d s v).smul_const (plane O v)

end Gravity.ClockSymbol
