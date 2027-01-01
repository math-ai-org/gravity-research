module
public import Gravity.ClockCayley

/-! From a real symmetric covariance to the complex pair coefficient.
Columns of A identify the positive-frequency eigenspace of J. -/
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

def conjugate (A : Matrix α σ ℂ) := Aᴴᵀ
def coefficient (D : Matrix α α ℂ) (A : Matrix α σ ℂ) :=
  (2:ℂ)⁻¹ • (Aᵀ * cayley D * A)

omit [Fintype σ] [DecidableEq σ] [Fintype α] [DecidableEq α] in
theorem conjugateEntry (i : α) (j : σ) : conjugate A i j = conj (A i j) := rfl

omit [Fintype σ] [DecidableEq σ] [Fintype α] [DecidableEq α] in
theorem transposeAdjoint (A : Matrix α σ ℂ) : (conjugate A)ᴴ = Aᵀ := by
  ext i j
  simp [conjugate]

omit [Fintype σ] [DecidableEq σ] in
theorem symmetricCoefficient (ht : Dᵀ = D) (A : Matrix α σ ℂ) :
    (coefficient D A)ᵀ = coefficient D A := by
  rw [coefficient, transpose_smul, transpose_mul, transpose_mul, transpose_transpose,
    transposeCayley ht, Matrix.mul_assoc]

omit [DecidableEq α] in
theorem columnNorm (h : Aᴴ * A = (2:ℂ) • (1 : Matrix σ σ ℂ)) : ‖A‖^2 ≤ 2 := by
  rw [pow_two, ← l2_opNorm_conjTranspose_mul_self, h, norm_smul, norm_ofNat]
  apply mul_le_of_le_one_right (by norm_num)
  cases isEmpty_or_nonempty σ with
  | inl h => rw [Subsingleton.elim (1 : Matrix σ σ ℂ) 0, norm_zero]; norm_num
  | inr h => exact (norm_one : ‖(1 : Matrix σ σ ℂ)‖ = 1).le

theorem contraction (hp : D.PosDef) (h : Aᴴ * A = (2:ℂ) • (1 : Matrix σ σ ℂ)) :
    ‖coefficient D A‖ < 1 := by
  have tr : (conjugate A)ᴴ * conjugate A = (2:ℂ) • (1 : Matrix σ σ ℂ) := by
    rw [transposeAdjoint, conjugate, ← transpose_mul, h, transpose_smul, transpose_one]
  have atn : ‖Aᵀ‖^2 ≤ 2 := by
    rw [← transposeAdjoint, l2_opNorm_conjTranspose]
    exact columnNorm tr
  have est : ‖Aᵀ‖ * ‖A‖ ≤ 2 := by
    nlinarith [sq_nonneg (‖Aᵀ‖-‖A‖), columnNorm h]
  rw [coefficient, norm_smul, norm_inv, norm_ofNat, inv_mul_lt_iff₀ (by norm_num), mul_one]
  apply lt_of_le_of_lt ((l2_opNorm_mul _ _).trans
    (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg A)))
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right est (norm_nonneg _)).trans_lt (by linarith [cayleyNorm hp])

theorem frequency (ha : Aᴴ * A = (2:ℂ) • (1 : Matrix σ σ ℂ))
    (h : A * Aᴴ = 1 - I • J) : J*A = I • A := by
  have e := Matrix.mul_assoc A Aᴴ A
  rw [ha, h, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_one, two_smul] at e
  have k : I • (J*A) = -A := by
    calc
      _ = A - (A - I • (J*A)) := by abel
      _ = -A := by rw [e]; abel
  have t := congrArg (I • ·) k
  rw [smul_smul, I_mul_I, neg_one_smul, smul_neg] at t
  exact neg_injective t

theorem intertwine (hp : D.PosSemidef) (p : D*J*D = J) (tr : Jᵀ = -J)
    (ha : Aᴴ * A = (2:ℂ) • (1 : Matrix σ σ ℂ)) (h : A * Aᴴ = 1 - I • J) :
    conjugate A * coefficient D A = cayley D * A := by
  have ht : conjugate A * Aᵀ = 1 + I • J := by
    rw [conjugate, ← transpose_mul, h, transpose_sub, transpose_one, transpose_smul, tr,
      smul_neg, sub_neg_eq_add]
  rw [coefficient, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ht, Matrix.add_mul,
    Matrix.one_mul, Matrix.smul_mul, anti hp p, smul_neg, ← sub_eq_add_neg, Matrix.sub_mul,
    Matrix.smul_mul, Matrix.mul_assoc, frequency ha h, Matrix.mul_smul, smul_smul, I_mul_I,
    neg_one_smul, sub_neg_eq_add, ← two_smul ℂ, inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

theorem nullEquation (hp : D.PosSemidef) (p : D*J*D = J) (tr : Jᵀ = -J)
    (ha : Aᴴ * A = (2:ℂ) • (1 : Matrix σ σ ℂ)) (h : A * Aᴴ = 1 - I • J) :
    (1 + I • (D*J)) * (A + conjugate A * coefficient D A) = 0 := by
  have eq : D - D*cayley D = 1 + cayley D := by
    have l := (cayleyEq hp).1
    rw [Matrix.add_mul, Matrix.one_mul] at l
    calc
      _ = 1 + ((D-1) - D*cayley D) := by abel
      _ = _ := by rw [← l]; abel
  have e : J*(A + cayley D*A) = I • ((1 - cayley D)*A) := by
    rw [Matrix.mul_add, frequency ha h, ← Matrix.mul_assoc, anti hp p, Matrix.neg_mul,
      Matrix.mul_assoc, frequency ha h, Matrix.mul_smul, Matrix.sub_mul, Matrix.one_mul,
      smul_sub, sub_eq_add_neg]
  rw [intertwine hp p tr ha h, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul,
    Matrix.mul_assoc, e, Matrix.mul_smul, smul_smul, I_mul_I, neg_one_smul,
    ← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, eq, Matrix.add_mul, Matrix.one_mul,
    add_neg_cancel]

end Gravity.ClockBoson
