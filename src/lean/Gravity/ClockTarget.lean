module
public import Gravity.ClockRowCovariance

/-! A single finite truncation controls the covariance of every bounded
real row gradient. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockBoson
open ClockTruncation ClockFock ClockPackets Module Filter Topology Complex
open scoped ComplexInnerProductSpace ComplexConjugate

variable {σ : Type} [Fintype σ] [DecidableEq σ]

open SpinWave SpinFourier SpinRows ClockSymbol Set
open scoped Matrix ComplexOrder MatrixOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι] {o : ι → Op (ClockPackets.One σ)}

def model (o : ι → Op (ClockPackets.One σ)) (D : Cov σ) (n : ℕ) (F : Test ι) :=
  Real.sqrt (∑ i, ∑ j, (ClockPackets.slope o F i).re * (ClockPackets.slope o F j).re *
    pushCov D o i j) / Real.sqrt n

def loss (o : ι → Op (ClockPackets.One σ)) (D : Cov σ) (x : Amplitudes σ) :=
  ∑ i, ∑ j, |(covariance o x i j).re - pushCov D o i j|

omit [DecidableEq ι] in
theorem lossLimit (ho : ∀ i, IsSelfAdjoint (o i)) {D : Cov σ} (hp : D.PosSemidef)
    (hs : Dᵀ = D) (p : D * symplectic σ * D = symplectic σ) :
    Tendsto (fun k => loss o D (amplitudes (squeezed D (frame σ) k))) atTop (𝓝 0) := by
  have t (i j : ι) : Tendsto (fun k =>
      |(covariance o (amplitudes (squeezed D (frame σ) k)) i j).re - pushCov D o i j|)
      atTop (𝓝 0) := by simpa using ((rowLimit ho hp hs p i j).sub_const (pushCov D o i j)).abs
  simpa [loss] using tendsto_finsetSum Finset.univ (fun i _ =>
    tendsto_finsetSum Finset.univ (fun j _ => t i j))

theorem roots (a b : ℝ) : |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a-b| := by
  by_cases ha : 0 ≤ a
  · simpa only [Real.sq_sqrt ha] using rootError (Real.sqrt_nonneg a) (b := b)
  by_cases hb : 0 ≤ b
  · rw [abs_sub_comm, abs_sub_comm a]
    simpa only [Real.sq_sqrt hb] using rootError (Real.sqrt_nonneg b) (b := a)
  rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge ha), Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hb),
    sub_zero, abs_zero]
  exact Real.sqrt_nonneg _

theorem slopeReal {F : Test ι} (h : ∀ z, conj (F z) = F z)
    (o : ι → Op (ClockPackets.One σ)) (i : ι) :
    ((ClockPackets.slope o F i).re : ℂ) = ClockPackets.slope o F i := by
  rw [ClockPackets.slope, diffApply, realDerivative F h]

omit [DecidableEq ι] in
theorem realQuadratic (d : ι → ℂ) (h : ∀ i, ((d i).re : ℂ) = d i) (g : ι → ι → ℂ) :
    quadratic g d = ∑ i, ∑ j, (d i).re * (d j).re * (g i j).re := by
  rw [quadratic, re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_lhs => rw [← h i, ← h j, conj_ofReal, ← ofReal_mul, mul_re, ofReal_re, ofReal_im,
    zero_mul, sub_zero]

theorem compare {F : Test ι} (h : ∀ z, conj (F z) = F z) (D : Cov σ) (n : ℕ)
    (x : Amplitudes σ) {M : ℝ} (bound : ∀ i, ‖ClockPackets.slope o F i‖ ≤ M) :
    |predicted o x n F - model o D n F| ≤ Real.sqrt (M^2 * loss o D x) / Real.sqrt n := by
  let d := ClockPackets.slope o F
  have b (i : ι) : |(d i).re| ≤ M := (abs_re_le_norm _).trans (bound i)
  rw [predicted, model, ← sub_div, abs_div, abs_of_nonneg (Real.sqrt_nonneg _),
    realQuadratic _ (slopeReal h o)]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply (roots _ _).trans
  apply Real.sqrt_le_sqrt
  rw [← Finset.sum_sub_distrib, loss, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [← mul_sub, abs_mul, abs_mul, pow_two]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (b i) (b j) (abs_nonneg _)
    ((abs_nonneg _).trans (b i))) (abs_nonneg _)

theorem prepare (ho : ∀ i, IsSelfAdjoint (o i)) {D : Cov σ} (hp : D.PosSemidef)
    (hs : Dᵀ = D) (p : D * symplectic σ * D = symplectic σ) (n : ℕ)
    (M : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ (v : Vec σ) (u : Family σ), ‖v‖ = 1 ∧ Tracks u (amplitudes v) ∧
      (∀ᶠ N in atTop, ‖u N‖ = 1) ∧ ∀ F : Test ι, (∀ z, conj (F z) = F z) →
        (∀ i, ‖ClockPackets.slope o F i‖ ≤ M) → |predicted o (amplitudes v) n F - model o D n F| < ε := by
  have h := ((lossLimit ho hp hs p).const_mul (M^2)).sqrt.div_const (Real.sqrt n)
  rw [mul_zero, Real.sqrt_zero, zero_div] at h
  obtain ⟨k,hk⟩ := (h.eventually (gt_mem_nhds he)).exists
  let v := squeezed D (frame σ) k
  have hv : ‖v‖ = 1 := unit _ _
  obtain ⟨u,a,b⟩ := normalizedRows v hv
  exact ⟨v,u,hv,a,b,fun F hf hb => (compare hf D n (amplitudes v) hb).trans_lt hk⟩

end Gravity.ClockBoson
