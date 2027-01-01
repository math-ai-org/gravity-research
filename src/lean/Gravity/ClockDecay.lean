module
public import Gravity.ClockSeries
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-! A strict contraction in the one-particle norm controls the boundary
in every mode, even when the modes are coupled. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockBoson
open ClockTruncation ClockFock ClockPackets Module Filter Topology Complex
open scoped ComplexInnerProductSpace ComplexConjugate

variable {σ : Type} [Fintype σ] [DecidableEq σ]

open scoped Matrix Matrix.Norms.L2Operator

theorem parseval (w : Vec σ) : HasSum (fun m => ‖amplitudes w m‖^2) (‖w‖^2) := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) w.val
  norm_num at h
  exact h

theorem normSum (w : σ → Vec σ) :
    HasSum (fun m => ∑ i, ‖amplitudes (w i) m‖^2) (∑ i, ‖w i‖^2) :=
  by
    suffices ∀ s : Finset σ, HasSum (fun m => ∑ i ∈ s, ‖amplitudes (w i) m‖^2)
        (∑ i ∈ s, ‖w i‖^2) from this _
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (parseval (w i)).add ih

theorem contract (Z : Matrix σ σ ℂ) (w : σ → Vec σ) :
    ∑ i, ‖combine Z i w‖^2 ≤ ‖Z‖^2 * ∑ i, ‖w i‖^2 := by
  apply hasSum_le _ (normSum (fun i => combine Z i w)) ((normSum w).mul_left (‖Z‖^2))
  intro m
  let z := fun i => amplitudes (w i) m
  have h := pow_le_pow_left₀ (norm_nonneg _) (Z.l2_opNorm_mulVec z) 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h
  simpa only [combine, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, z, WithLp.ofLp_toLp] using h

def total (Z : Matrix σ σ ℂ) (k : ℕ) := ∑ i, ‖up i (piece Z k)‖^2

theorem exactEnergy (Z : Matrix σ σ ℂ) (k : ℕ) :
    ∑ i, ‖down i (piece Z k)‖^2 = 2*k*‖piece Z k‖^2 := by
  apply occupation
  push_cast
  exact grade Z k

theorem totalEq (Z : Matrix σ σ ℂ) (k : ℕ) :
    total Z k = (2*k + Fintype.card σ)*‖piece Z k‖^2 := by
  simp only [total, energy, Finset.sum_add_distrib, exactEnergy, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, add_mul]

theorem stepCost {Z : Matrix σ σ ℂ} (h : Zᵀ = Z) (k : ℕ) :
    2*((k+1:ℕ):ℝ) * ‖piece Z (k+1)‖^2 ≤ ‖Z‖^2 * total Z k := by
  rw [← exactEnergy]
  simp_rw [recurrence h]
  exact contract Z (fun i => up i (piece Z k))

theorem decay {Z : Matrix σ σ ℂ} (h : Zᵀ = Z) (hz : ‖Z‖ < 1) :
    Summable (total Z) := by
  have h1 : ‖Z‖^2 < 1 := by nlinarith [norm_nonneg Z]
  obtain ⟨r,hr,hr1⟩ := exists_between h1
  have p : 0 < r - ‖Z‖^2 := sub_pos.mpr hr
  apply summable_of_ratio_norm_eventually_le hr1
  obtain ⟨m,hm⟩ := exists_nat_gt ((Fintype.card σ:ℝ) * ‖Z‖^2 / (r-‖Z‖^2))
  filter_upwards [eventually_ge_atTop m] with k hk
  have t : 0 < (2:ℝ) * ((k+1:ℕ):ℝ) := by positivity
  have hkm : (m:ℝ) ≤ 2 * ((k+1:ℕ):ℝ) := by exact_mod_cast (show m ≤ 2*(k+1) by omega)
  have b := (div_lt_iff₀ p).mp (hm.trans_le hkm)
  have pos (j : ℕ) : 0 ≤ total Z j := by unfold total; positivity
  rw [Real.norm_of_nonneg (pos _), Real.norm_of_nonneg (pos _)]
  apply le_of_mul_le_mul_left _ t
  have e := mul_le_mul_of_nonneg_left (stepCost h k)
    (show (0:ℝ) ≤ 2 * ((k+1:ℕ):ℝ) + Fintype.card σ by positivity)
  rw [totalEq Z (k+1)]
  linarith only [e, mul_le_mul_of_nonneg_right b.le (pos k)]

theorem boundaryLimit {Z : Matrix σ σ ℂ} (h : Zᵀ = Z) (hz : ‖Z‖ < 1) :
    Tendsto (fun k => ∑ i, ‖down i (partialState Z k) -
      combine Z i (fun j => up j (partialState Z k))‖^2) atTop (𝓝 0) := by
  simp_rw [boundary h, norm_neg]
  have e := (decay h hz).tendsto_atTop_zero.const_mul (‖Z‖^2)
  rw [mul_zero] at e
  exact squeeze_zero (fun k => by positivity) (fun k => contract Z (fun i => up i (piece Z k))) e

end Gravity.ClockBoson
