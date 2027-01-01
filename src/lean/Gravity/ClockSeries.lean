module
public import Gravity.ClockPairs

/-! Exact identities for finite truncations of the pair creation series.
The equation for a squeezed vacuum fails only at the last occupied degree. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockBoson
open ClockTruncation ClockFock ClockPackets Module Filter Topology Complex
open scoped ComplexInnerProductSpace ComplexConjugate

variable {σ : Type} [Fintype σ] [DecidableEq σ]

open scoped Matrix

def piece (Z : Matrix σ σ ℂ) : ℕ → Vec σ
  | 0 => ketBasis 0
  | k+1 => ((k:ℂ)+1)⁻¹ • pair Z (piece Z k)

def partialState (Z : Matrix σ σ ℂ) (k : ℕ) := ∑ j ∈ Finset.range (k+1), piece Z j

theorem grade (Z : Matrix σ σ ℂ) (k : ℕ) :
    particles (piece Z k) = (2*(k:ℂ)) • piece Z k := by
  induction k with
  | zero => simp [piece, particlesApply, downKet]
  | succ k ih =>
    rw [piece, map_smul, pairGrade Z _ ih, Nat.cast_add, Nat.cast_one, mul_add, mul_one,
      smul_comm ((k:ℂ)+1)⁻¹]

theorem recurrence {Z : Matrix σ σ ℂ} (h : Zᵀ = Z) (i : σ) (k : ℕ) :
    down i (piece Z (k+1)) = combine Z i (fun j => up j (piece Z k)) := by
  have step (m : ℕ) : ((m:ℂ)+1) • piece Z (m+1) = pair Z (piece Z m) := by
    rw [piece, smul_inv_smul₀ (by exact_mod_cast (Nat.succ_ne_zero m) : (m:ℂ)+1 ≠ 0)]
  induction k with
  | zero => simp [piece, lowerPair h, downKet]
  | succ k ih =>
    let w := combine Z i (fun j => up j (piece Z (k+1)))
    have eq : pair Z (down i (piece Z (k+1))) = ((k:ℂ)+1) • w := by
      rw [ih]
      unfold w combine
      simp only [map_sum, map_smul, commutePair, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← step, map_smul, smul_comm ((k:ℂ)+1) (Z i j)]
    rw [piece, map_smul, lowerPair h, eq]
    change _ • (_ • w + w) = w
    rw [show ((k:ℂ)+1) • w + w = ((k:ℂ)+1+1) • w by rw [add_smul ((k:ℂ)+1) 1, one_smul], Nat.cast_add, Nat.cast_one,
      inv_smul_smul₀ (by exact_mod_cast (Nat.succ_ne_zero (k+1)) : (k:ℂ)+1+1 ≠ 0)]

theorem boundary {Z : Matrix σ σ ℂ} (h : Zᵀ = Z) (i : σ) (k : ℕ) :
    down i (partialState Z k) - combine Z i (fun j => up j (partialState Z k)) =
      -combine Z i (fun j => up j (piece Z k)) := by
  induction k with
  | zero => simp [partialState, piece, downKet]
  | succ k ih =>
    have e : partialState Z (k+1) = partialState Z k + piece Z (k+1) := Finset.sum_range_succ _ _
    rw [e, map_add, recurrence h]
    simp only [combine, map_add, smul_add, Finset.sum_add_distrib] at ih ⊢
    rw [sub_eq_iff_eq_add.mp ih]
    abel

theorem vacuum (Z : Matrix σ σ ℂ) (k : ℕ) :
    ⟪ketBasis 0,partialState Z k⟫ = 1 := by
  have e (j : ℕ) : ⟪ketBasis 0,piece Z (j+1)⟫ = 0 := by
    have t := congrArg (fun w : Vec σ => ⟪w,ketBasis 0⟫) (grade Z (j+1))
    have z : ⟪particles (piece Z (j+1)),ketBasis 0⟫ = 0 := by
      rw [particlesApply, sum_inner]
      apply Finset.sum_eq_zero
      intro i _
      rw [adjoint, downKet]
      simp
    change ⟪particles _,_⟫ = ⟪_ • _,_⟫ at t
    rw [z, bra] at t
    have ne : conj (2*((j+1:ℕ):ℂ)) ≠ 0 := by simp; exact_mod_cast Nat.succ_ne_zero j
    rw [← inner_conj_symm, (mul_eq_zero.mp t.symm).resolve_left ne, map_zero]
  rw [partialState, inner_sum, Finset.sum_range_succ', Finset.sum_eq_zero (fun j _ => e j),
    zero_add, piece, get, coordinate]
  simp [basis]

theorem lowerNorm (Z : Matrix σ σ ℂ) (k : ℕ) : 1 ≤ ‖partialState Z k‖ := by
  have e : ‖(ketBasis (σ := σ) 0)‖ = 1 := by
    have q := vacuum Z 0
    simp only [partialState, zero_add, Finset.sum_range_one, piece, inner_self_eq_norm_sq_to_K] at q
    norm_cast at q
    have t : ‖(ketBasis (σ := σ) 0)‖ ^ 2 = 1 := ofReal_injective (q.trans ofReal_one.symm)
    nlinarith [norm_nonneg (ketBasis (σ := σ) 0)]
  have b := norm_inner_le_norm (𝕜 := ℂ) (ketBasis 0) (partialState Z k)
  rwa [vacuum, norm_one, e, one_mul] at b

end Gravity.ClockBoson
