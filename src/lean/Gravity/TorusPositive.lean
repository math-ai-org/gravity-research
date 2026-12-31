module
public import Gravity.TorusIntegral

/-! A positive energy for a scalar wave on a Lorentzian metric.
The multiplier is the normal, so large shifts are allowed. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusPositive
open HarmonicJets (Index Vec)
open TorusCoordinates (Mat)
open TorusDensitized TorusADM
open TorusPivot (Symmetric)
open scoped Matrix

abbrev State := ℝ × Vec
def flux (M : Mat) (v : State) (i : Index) :=
  2 * (M *ᵥ v.2) 0 * (M *ᵥ v.2) i - M 0 i * (v.2 ⬝ᵥ M *ᵥ v.2 + v.1*v.1)

def energy (M : Mat) (v : State) := flux M v 0
def tail (w : Vec) : Shift := fun i => w i.succ

theorem schur (M : Mat) (s : Symmetric M) (w : Vec) :
    (M *ᵥ w) 0 ^ 2 - M 0 0 * (w ⬝ᵥ M *ᵥ w) =
    ∑ i : Fin 3, ∑ j : Fin 3, w i.succ * w j.succ *
      (M 0 i.succ * M 0 j.succ - M 0 0 * M i.succ j.succ) := by
  have e : (M *ᵥ w) 0 ^ 2 - M 0 0 * (w ⬝ᵥ M *ᵥ w) =
      ∑ i, ∑ j, w i * w j * (M 0 i * M 0 j - M 0 0 * M i j) := by
    simp only [sq,Matrix.mulVec,dotProduct,Finset.sum_mul,Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [e,Fin.sum_univ_succ]
  simp only [sub_self,mul_zero,Finset.sum_const_zero,zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_succ (n := 3),s i.succ 0,mul_comm (M 0 i.succ) (M 0 0),sub_self,
    mul_zero,zero_add]

variable {G : Mat} {N : ℝ} {β : Shift} (a : Split G N β) (s : Symmetric G)
include a s

theorem time : H G 0 0 = -(vol G / N^2) := by
  simp only [H,Matrix.smul_apply,smul_eq_mul,inverseTime a s,normal,Fin.cons_zero]
  ring

theorem factor (i j : Fin 3) : H G 0 i.succ * H G 0 j.succ - H G 0 0 * H G i.succ j.succ =
    (vol G)^2 / N^2 * (space G)⁻¹ i j := by
  rw [time a s]
  simp only [H,Matrix.smul_apply,smul_eq_mul,inverseTime a s,inverseSpace a s,
    normal,Fin.cons_succ,Pi.neg_apply]
  ring

theorem decomposition (v : State) :
    energy (H G) v = ((H G *ᵥ v.2) 0)^2 +
      (vol G)^2 / N^2 * (tail v.2 ⬝ᵥ (space G)⁻¹ *ᵥ tail v.2) + vol G / N^2 * v.1^2 := by
  have k := schur (H G) (TorusConnection.symH s) v.2
  have e : (H G *ᵥ v.2) 0 ^ 2 - H G 0 0 * (v.2 ⬝ᵥ H G *ᵥ v.2) =
      (vol G)^2 / N^2 * (tail v.2 ⬝ᵥ (space G)⁻¹ *ᵥ tail v.2) := by
    rw [k]
    simp only [factor a s,dotProduct,Matrix.mulVec,tail,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [energy,flux,← e,time a s]
  ring

theorem positive {v : State} (nz : v ≠ 0) : 0 < energy (H G) v := by
  have g : G.det < 0 := by
    rw [determinant a s,neg_mul]
    exact neg_neg_of_pos (mul_pos (sq_pos_of_pos a.lapse) a.positive.det_pos)
  have y := TorusDensitized.positive g
  have n := a.lapse
  rw [decomposition a s]
  by_cases b : tail v.2 = 0
  · rw [b,zero_dotProduct,mul_zero,add_zero]
    have l : (H G *ᵥ v.2) 0 = -(vol G / N^2) * v.2 0 := by
      rw [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,time a s,Finset.sum_eq_zero,add_zero]
      exact fun i _ => mul_eq_zero_of_right _ (congrFun b i)
    rw [l]
    by_cases e : v.2 0 = 0
    · have m : v.1 ≠ 0 := fun z => nz (Prod.ext z (funext fun i => by
        cases i using Fin.cases with
        | zero => exact e
        | succ j => exact congrFun b j))
      positivity
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero
        (mul_ne_zero (neg_ne_zero.mpr (by positivity)) e)) (by positivity)
  · have p := a.positive.inv.dotProduct_mulVec_pos b
    simp only [star_trivial] at p
    positivity

end Gravity.TorusPositive
