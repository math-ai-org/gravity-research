module
public import Gravity.TorusScheme

noncomputable section
@[expose] public section
namespace Gravity.TorusIncidence
open SpinRows SpinChart Filter Set
open scoped Topology ComplexInnerProductSpace ComplexConjugate ContDiff

open TorusModes TorusScheme SpinContinuum
open scoped Real

def angle {m : ℕ} (j : low m) (i : Fin 3) :=
  π * (j.val.1 i : ℝ) / rows m

def spectrum {m : ℕ} (j : low m) :=
  ∑ i, Real.sin (angle j i) ^ 2

def frequency {m : ℕ} (j : low m) :=
  2 * (1/48 : ℝ) * rows m * Real.sqrt (spectrum j)

variable {m : ℕ} (j : low m)

theorem range (i : Fin 3) : |angle j i| ≤ π / 2 := by
  have a := (PiLp.norm_apply_le (wave j.val) i).trans (le_of_lt j.property)
  change ‖(j.val.1 i : ℝ)‖ ≤ 2 * (m:ℝ) at a
  rw [Real.norm_eq_abs] at a
  have b : 0 < (rows m : ℝ) := by exact_mod_cast rowPos m
  rw [angle,abs_div,abs_mul,abs_of_pos Real.pi_pos,abs_of_pos b]
  apply (div_le_iff₀ b).mpr
  have h : 2 * (m:ℝ) ≤ (rows m : ℝ) / 2 := by unfold rows;push_cast;linarith
  linarith [mul_le_mul_of_nonneg_left (a.trans h) Real.pi_pos.le]

theorem lower (i : Fin 3) (h : j.val.1 i ≠ 0) :
    2 / (rows m : ℝ) ≤ |Real.sin (angle j i)| := by
  have a : 1 ≤ |(j.val.1 i : ℝ)| := by exact_mod_cast Int.one_le_abs h
  have b : 0 < (rows m : ℝ) := by exact_mod_cast rowPos m
  have e : Real.sin |angle j i| ≤ |Real.sin (angle j i)| := by
    rcases le_total 0 (angle j i) with r|r
    · rw [abs_of_nonneg r];exact le_abs_self _
    rw [abs_of_nonpos r,Real.sin_neg];exact neg_le_abs _
  refine le_trans ?_ ((Real.mul_le_sin (abs_nonneg _) (range j i)).trans e)
  rw [angle,abs_div,abs_mul,abs_of_pos Real.pi_pos,abs_of_pos b]
  have p := Real.pi_pos
  field_simp
  linarith

theorem bounds (u : j.val.1 ≠ 0) :
    4 * (1/48 : ℝ) ≤ frequency j ∧ frequency j < (rows m : ℝ) := by
  have b : 0 < (rows m : ℝ) := by exact_mod_cast rowPos m
  obtain ⟨i,h⟩ : ∃ i, j.val.1 i ≠ 0 := Function.ne_iff.mp u
  have k : |Real.sin (angle j i)| ≤ Real.sqrt (spectrum j) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum
      (fun i _ => sq_nonneg (Real.sin (angle j i))) (Finset.mem_univ i))
  have r := (div_le_iff₀ b).mp ((lower j i h).trans k)
  have v : spectrum j ≤ 3 := by
    refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => Real.sin_sq_le_one
      (angle j i))).trans ?_
    norm_num
  have t : Real.sqrt (spectrum j) ≤ 2 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by linarith⟩
  rw [frequency]
  constructor
  · linarith
  nlinarith

end Gravity.TorusIncidence
