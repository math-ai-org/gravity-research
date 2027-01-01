module
public import Gravity.ClockBoson

/-! Adjointness and canonical commutation relations on the finite domain. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockBoson
open ClockTruncation ClockFock ClockPackets Module Filter Topology Complex
open scoped ComplexInnerProductSpace ComplexConjugate

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem bra (c : ℂ) (v w : Vec σ) : ⟪c • v,w⟫ = conj c * ⟪v,w⟫ :=
  inner_smul_left v w c

theorem adjoint (i : σ) (v w : Vec σ) : ⟪up i v,w⟫ = ⟪v,down i w⟫ := by
  induction v using finiteInduction with
  | ket n =>
    rw [upKet, bra, get, get, annihilation, conj_ofReal]
    have e : Function.update n i (n i + 1) = raise i n := by
      funext j
      by_cases h : j = i
      · subst j; simp [raise]
      · simp [raise, h, Ne.symm h]
    change _ = (Real.sqrt ((n i:ℝ)+1) : ℂ) * amplitudes w (Function.update n i (n i+1))
    rw [e]
  | zero => simp
  | add _ _ h k => rw [map_add, inner_add_left, h, k, inner_add_left]
  | smul _ _ h => rw [map_smul, bra, h, bra]

theorem upComm (i j : σ) (v : Vec σ) : up i (up j v) = up j (up i v) := by
  by_cases h : i = j
  · rw [h]
  have e (n : Index σ) : raise i (raise j n) = raise j (raise i n) := by
    funext k
    unfold raise
    omega
  induction v using finiteInduction with
  | ket n =>
    simp only [upKet, map_smul, e, show raise j n i = n i by simp [raise, Ne.symm h],
      show raise i n j = n j by simp [raise, h]]
    rw [smul_comm]
  | zero => simp
  | add _ _ a b => rw [map_add, map_add, a, b, map_add, map_add]
  | smul _ _ a => rw [map_smul, map_smul, a, map_smul, map_smul]

theorem number (i : σ) (n : Index σ) : up i (down i (ketBasis n)) = (n i : ℂ) • ketBasis n := by
  by_cases h : n i = 0
  · simp [downKet, h]
  rw [downKet, map_smul, upKet, restore i n h, smul_smul]
  have e : ((lower i n i : ℝ) + 1) = (n i:ℝ) := by
    exact_mod_cast (show lower i n i + 1 = n i by simp [lower]; omega)
  rw [e, ← ofReal_mul, Real.mul_self_sqrt (by positivity), ofReal_natCast]

theorem same (i : σ) (n : Index σ) :
    down i (up i (ketBasis n)) = up i (down i (ketBasis n)) + ketBasis n := by
  rw [number, upKet, map_smul, downKet, eraseRaise, smul_smul,
    show raise i n i = n i + 1 by simp [raise], Nat.cast_add, Nat.cast_one,
    ← ofReal_mul, Real.mul_self_sqrt (by positivity), ofReal_add, ofReal_one,
    ofReal_natCast, add_smul, one_smul]

theorem different {i j : σ} (h : i ≠ j) (n : Index σ) :
    down i (up j (ketBasis n)) = up j (down i (ketBasis n)) := by
  have e : lower i (raise j n) = raise j (lower i n) := by
    funext k
    by_cases eq : k = i
    · subst k; simp [lower, raise, Ne.symm h]
    · simp [lower, raise, eq]
  rw [upKet, map_smul, downKet, downKet, map_smul, upKet, e,
    show raise j n i = n i by simp [raise, Ne.symm h],
    show lower i n j = n j by simp [lower, Ne.symm h], smul_comm]

theorem ccr (i j : σ) (v : Vec σ) :
    down i (up j v) = up j (down i v) + (if i = j then (1:ℂ) else 0) • v := by
  induction v using finiteInduction with
  | ket n =>
    by_cases h : i = j
    · subst j; rw [same, ite_eq_left rfl, one_smul]
    · rw [different h, ite_eq_right h, zero_smul, add_zero]
  | zero => simp
  | add _ _ a b =>
    simp only [map_add, a, b, smul_add]
    abel
  | smul c v a =>
    simp only [map_smul, a, smul_add]
    rw [smul_comm c (ite _ _ _)]

theorem energy (i : σ) (v : Vec σ) : ‖up i v‖^2 = ‖down i v‖^2 + ‖v‖^2 := by
  have h : ⟪up i v,up i v⟫ = ⟪down i v,down i v⟫ + ⟪v,v⟫ := by
    rw [adjoint, ccr, ite_eq_left rfl, one_smul, inner_add_right]
    congr 1
    rw [← inner_conj_symm, adjoint, inner_conj_symm]
  simp only [inner_self_eq_norm_sq_to_K] at h
  norm_cast at h

end Gravity.ClockBoson
