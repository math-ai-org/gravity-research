module
public import Gravity.ClockPosition

/-! The principal symbol determined by the row Lie law. The sign corresponds
to i[JQ(f),JQ(g)] and hence to the row bracket of g with f. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockSymbol
open SpinFourier SpinWave SpinLimit ClockDuhamel MeasureTheory Complex
open scoped Real FourierTransform

variable {ι E : Type} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable [DecidableEq ι]

def bracketTerm (f g : Test ι) (p a : ι) := times (diff f p) (diff g a)

def principal (c : ι → ι → ι → ℝ) (f g : Test ι) : Test ι :=
  ∑ b, ∑ a, ∑ p, c p a b • coord b (bracketTerm f g p a)

def ordered (O : ι → Op E) (c : ι → ι → ι → ℝ) (f g : Test ι) :=
  ∑ b, ∑ a, ∑ p, c p a b • (quantize O (bracketTerm f g p a) * O b)

def orderCost (c : ι → ι → ι → ℝ) (L : ℝ) (f g : Test ι) :=
  ∑ b, ∑ a, ∑ p, |c p a b| * coordCost c L b (bracketTerm f g p a)

omit [DecidableEq ι] in
theorem quantizeSum {O : ι → Op E} (ho : ∀ i, IsSelfAdjoint (O i)) (F : ι → Test ι) :
    quantize O (∑ i, F i) = ∑ i, quantize O (F i) := by
  have e (w : Space ι) : kernel O (∑ i, F i) w = ∑ i, kernel O (F i) w := by
    simp [kernel, FourierTransform.fourier_sum, Finset.sum_smul]
  unfold quantize
  simp_rw [e]
  exact integral_finsetSum _ fun i _ => finite ho (F i)

omit [DecidableEq ι] [CompleteSpace E] in
theorem quantizeScale (O : ι → Op E) (r : ℝ) (f : Test ι) :
    quantize O (r • f) = r • quantize O f := by
  unfold quantize
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards with w
  rw [kernel, kernel, ← Complex.coe_smul, FourierTransform.fourier_smul,
    smul_apply, smul_eq_mul, mul_smul, Complex.coe_smul]

theorem ordering {O : ι → Op E} {c : ι → ι → ι → ℝ} {J L : ℝ}
    (ho : ∀ i, IsSelfAdjoint (O i)) (law : LieLaw O J c) (op : ∀ i, ‖O i‖ ≤ L)
    (hj : 0 < J) (f g : Test ι) :
    ‖J • ordered O c f g - J • quantize O (principal c f g)‖ ≤ orderCost c L f g := by
  rw [norm_sub_rev]
  simp only [ordered, principal, orderCost, quantizeSum ho, quantizeScale, Finset.smul_sum,
    ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)))
  rw [← smul_sub, ← smul_sub, smul_comm J, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hj]
  exact mul_le_mul_of_nonneg_left (position ho law op hj b _) (abs_nonneg _)

omit [DecidableEq ι] in
theorem sumIntegral {α V : Type} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {F : ι → α → V} {Y : ι → V}
    (h : ∀ i, Integrable (F i) μ ∧ (∫ z, F i z ∂μ) = Y i) :
    Integrable (fun z => ∑ i, F i z) μ ∧ (∫ z, ∑ i, F i z ∂μ) = ∑ i, Y i := by
  refine ⟨integrable_finsetSum _ (fun i _ => (h i).1), ?_⟩
  rw [integral_finsetSum _ (fun i _ => (h i).1)]
  exact Finset.sum_congr rfl fun i _ => (h i).2

def leading (O : ι → Op E) (c : ι → ι → ι → ℝ) (f g : Test ι) (z : Pair ι) :=
  ∑ b, ∑ a, ∑ p, c p a b • (coupled O (diff f p) (diff g a) z * O b)

theorem leadIntegral {O : ι → Op E} (ho : ∀ i, IsSelfAdjoint (O i))
    (c : ι → ι → ι → ℝ) (f g : Test ι) :
    Integrable (leading O c f g) ∧ (∫ z, leading O c f g z) = ordered O c f g := by
  unfold leading ordered
  refine sumIntegral fun b => sumIntegral fun a => sumIntegral fun p => ?_
  have h := rightIntegral (finitePair ho (diff f p) (diff g a)) (O b)
  refine ⟨h.1.smul (c p a b), ?_⟩
  rw [integral_smul, h.2, bracketTerm, compose ho]

omit [CompleteSpace E] in
theorem leadMode (O : ι → Op E) (c : ι → ι → ι → ℝ) (f g : Test ι) (w v : Space ι) :
    leading O c f g (w,v) =
      ((𝓕 f) w * (𝓕 g) v) • I • (plane O (w+v) * wave O (pairFreq c (freq w) (freq v))) := by
  simp only [leading, coupled, fourierDiff, wave, pairFreq, coeff, Finset.mul_sum,
    Finset.sum_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun p _ => ?_
  simp only [smul_mul_assoc, mul_smul_comm, ← Complex.coe_smul, smul_smul, ofReal_mul]
  congr 1
  ring

end Gravity.ClockSymbol
