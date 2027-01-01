module
public import Gravity.ClockConcentration

/-! The limiting covariance of all row observables is computed on the same
occupation amplitudes. Projecting out the scalar part commutes with the limit. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockPackets
open ClockOccupation ClockTruncation ClockFock SpinRows SpinWave Filter Topology
open scoped ComplexInnerProductSpace

variable {σ : Type} [Fintype σ] [DecidableEq σ]

open ClockSymbol Complex
open scoped ComplexConjugate
variable {ι : Type} [Fintype ι] {u v : Family σ} {x y : Amplitudes σ}

def pairing (x y : Amplitudes σ) := ∑' m, star (x m) * y m

def projectOff (x y : Amplitudes σ) := y - pairing x y • x

theorem projected (a : Tracks u x) (b : Tracks v y) :
    Tracks (fun N => horizontal (u N) (v N)) (projectOff x y) := by
  have scale := a.scale (innerLimit a b).neg
  apply Tracks.equal (u := fun N => v N + (-⟪u N,v N⟫) • u N)
  · unfold projectOff
    rw [sub_eq_add_neg, ← neg_smul]
    exact b.add scale
  · filter_upwards with N
    rw [horizontalApply, neg_smul, sub_eq_add_neg]

def vector (o : ι → Op (One σ)) (u : Family σ) (N : ℕ) (i : ι) :=
  horizontal (u N) (fluct N (o i) (u N))

def covariance (o : ι → Op (One σ)) (x : Amplitudes σ) (i j : ι) :=
  pairing (projectOff x (quad (o i) x)) (projectOff x (quad (o j) x))

def deviation (o : ι → Op (One σ)) (u : Family σ) (x : Amplitudes σ) (N : ℕ) :=
  ∑ i, ∑ j, ‖⟪vector o u N i, vector o u N j⟫ - covariance o x i j‖

theorem gramLimit (a : Tracks u x) (o : ι → Op (One σ)) :
    Tendsto (deviation o u x) atTop (𝓝 0) := by
  have h (i j : ι) : Tendsto (fun N => ‖⟪vector o u N i, vector o u N j⟫ - covariance o x i j‖)
      atTop (𝓝 0) := by
    have t : Tendsto (fun N => ⟪vector o u N i, vector o u N j⟫) atTop (𝓝 (covariance o x i j)) :=
      innerLimit (projected a (toModes a (o i))) (projected a (toModes a (o j)))
    simpa using (t.sub_const (covariance o x i j)).norm
  simpa using! tendsto_finsetSum Finset.univ
    (fun i _ => tendsto_finsetSum Finset.univ (fun j _ => h i j))

def quadratic (g : ι → ι → ℂ) (d : ι → ℂ) := (∑ i, ∑ j, (conj (d i) * d j) * g i j).re

theorem squared (o : ι → Op (One σ)) (u : Family σ) (N : ℕ) (d : ι → ℂ) :
    ‖∑ i, d i • vector o u N i‖^2 =
    quadratic (fun i j => ⟪vector o u N i, vector o u N j⟫) d := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner]
  simp only [inner_sum, inner_smul_left, inner_smul_right, quadratic, mul_assoc, mul_left_comm]
  rfl

theorem discrepancy (o : ι → Op (One σ)) (u : Family σ) (x : Amplitudes σ)
    (N : ℕ) (d : ι → ℂ) {M : ℝ} (bound : ∀ i, ‖d i‖ ≤ M) :
    |‖∑ i, d i • vector o u N i‖^2 - quadratic (covariance o x) d| ≤ M^2 * deviation o u x N := by
  rw [squared, quadratic, quadratic, ← Complex.sub_re, deviation, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun i _ => ?_))
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [← mul_sub, norm_mul, norm_mul, norm_conj, pow_two]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (bound i) (bound j) (norm_nonneg _)
    ((norm_nonneg _).trans (bound i))) (norm_nonneg _)

theorem rootError {a b : ℝ} (ha : 0 ≤ a) :
    |a - Real.sqrt b| ≤ Real.sqrt |a^2-b| := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  by_cases h : 0 ≤ b
  · have e := Real.sq_sqrt h
    rcases le_total a (Real.sqrt b) with k | k
    · nlinarith [neg_le_abs (a^2-b)]
    · nlinarith [le_abs_self (a^2-b), Real.sqrt_nonneg b]
  · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge h), sub_zero]
    linarith [le_abs_self (a^2-b)]

theorem uniformGram (o : ι → Op (One σ)) (u : Family σ) (x : Amplitudes σ)
    (N : ℕ) (d : ι → ℂ) {M : ℝ} (bound : ∀ i, ‖d i‖ ≤ M) :
    |‖∑ i, d i • vector o u N i‖ - Real.sqrt (quadratic (covariance o x) d)| ≤
      Real.sqrt (M^2 * deviation o u x N) :=
  (rootError (norm_nonneg _)).trans (Real.sqrt_le_sqrt (discrepancy o u x N d bound))

end Gravity.ClockPackets
