module
public import Gravity.ClockPolarization

/-! Real quadratures of the canonical modes. The imaginary part of the
Gram matrix is fixed by the commutator, independently of squeezing. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockBoson
open ClockTruncation ClockFock ClockPackets Module Filter Topology Complex
open scoped ComplexInnerProductSpace ComplexConjugate

variable {σ : Type} [Fintype σ] [DecidableEq σ]
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {α : Type} [Fintype α] [DecidableEq α]
  {D J : Matrix α α ℂ} {A : Matrix α σ ℂ}

theorem downComm (i j : σ) (v : Vec σ) : down i (down j v) = down j (down i v) := by
  apply ext_inner_left ℂ
  intro w
  rw [← adjoint, ← adjoint, ← adjoint, ← adjoint, upComm]

def fieldMode (z : ℂ) (i : σ) := z • up i + conj z • down i

theorem fieldApply (z : ℂ) (i : σ) (v : Vec σ) :
    fieldMode z i v = z • up i v + conj z • down i v := rfl

theorem ket (c : ℂ) (v w : Vec σ) : ⟪v,c • w⟫ = c * ⟪v,w⟫ :=
  inner_smul_right v w c

theorem hermitian (z : ℂ) (i : σ) (v w : Vec σ) :
    ⟪fieldMode z i v,w⟫ = ⟪v,fieldMode z i w⟫ := by
  have e : ⟪down i v,w⟫ = ⟪v,up i w⟫ := by rw [← inner_conj_symm, ← adjoint, inner_conj_symm]
  rw [fieldApply, fieldApply, inner_add_left, inner_add_right, bra, bra, ket, ket, adjoint, e,
    starRingEnd_self_apply, add_comm]

theorem modeBracket (z w : ℂ) (i j : σ) (v : Vec σ) :
    fieldMode z i (fieldMode w j v) - fieldMode w j (fieldMode z i v) =
      (if i = j then conj z*w - z*conj w else 0) • v := by
  have a := upComm j i v
  have b := downComm j i v
  simp only [fieldApply, map_add, map_smul, ccr, a, b, smul_add, smul_smul]
  by_cases h : i = j
  · subst j; simp [sub_smul, mul_comm]; abel
  · simp [h, Ne.symm h, mul_comm]; abel

omit [DecidableEq α] [Fintype α] in
def field (A : Matrix α σ ℂ) (i : α) := ∑ j, fieldMode (A i j) j

omit [DecidableEq α] [Fintype α] in
theorem fieldSum (A : Matrix α σ ℂ) (i : α) (v : Vec σ) :
    field A i v = ∑ j, fieldMode (A i j) j v := by
  rw [field, LinearMap.sum_apply]

omit [DecidableEq α] [Fintype α] in
theorem self (A : Matrix α σ ℂ) (i : α) (v w : Vec σ) :
    ⟪field A i v,w⟫ = ⟪v,field A i w⟫ := by
  rw [fieldSum, fieldSum, sum_inner, inner_sum]
  exact Finset.sum_congr rfl fun j _ => hermitian _ _ _ _

omit [Fintype α] in
theorem bracket (h : A*Aᴴ = 1 - I • J) (tr : Jᵀ = -J) (i j : α) (v : Vec σ) :
    field A i (field A j v) - field A j (field A i v) = (2*I*J i j) • v := by
  have e : (∑ k, (conj (A i k) * A j k - A i k * conj (A j k))) = 2*I*J i j := by
    have id : (A*Aᴴ) j i - (A*Aᴴ) i j = 2*I*J i j := by
      have t : J j i = -J i j := congrFun (congrFun tr i) j
      rw [h, Matrix.sub_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.one_apply, t, smul_eq_mul, smul_eq_mul]
      by_cases he : i = j
      · simp only [he, ite_true]; ring
      · simp only [ite_eq_right he, ite_eq_right (Ne.symm he)]; ring
    rw [← id, Finset.sum_sub_distrib, Matrix.mul_apply, Matrix.mul_apply]
    simp [mul_comm]
  rw [fieldSum, fieldSum, fieldSum, fieldSum]
  simp only [map_sum]
  conv_lhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_sub_distrib, ← e, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.sum_sub_distrib]
  simp [modeBracket, ite_smul]

omit [Fintype α] in
theorem imaginary (h : A*Aᴴ = 1 - I • J) (tr : Jᵀ = -J) (i j : α)
    {v : Vec σ} (hv : ‖v‖ = 1) : (⟪field A i v,field A j v⟫).im = (J i j).re := by
  have e : ⟪field A i v,field A j v⟫ - conj ⟪field A i v,field A j v⟫ = 2*I*J i j := by
    rw [inner_conj_symm, self, self, ← inner_sub_right, bracket h tr, ket,
      inner_self_eq_norm_sq_to_K, hv]
    simp
  have t := congrArg Complex.im e
  simp only [sub_im, conj_im, mul_im, mul_re, I_re, I_im, show re 2 = 2 by norm_num, show im 2 = 0 by norm_num,
    mul_zero, zero_mul, sub_zero, zero_add, add_zero, mul_one] at t
  linarith

end Gravity.ClockBoson
