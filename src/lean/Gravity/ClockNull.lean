module
public import Gravity.ClockFields

/-! The squeezed relation on normalized vectors is a consequence of the
last-degree error and the Cayley identity. -/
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

def normalized (Z : Matrix σ σ ℂ) (k : ℕ) :=
  (↑(‖partialState Z k‖⁻¹) : ℂ) • partialState Z k

theorem unit (Z : Matrix σ σ ℂ) (k : ℕ) : ‖normalized Z k‖ = 1 := by
  have p := zero_lt_one.trans_le (lowerNorm Z k)
  rw [normalized, norm_smul, norm_real, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ p.ne']

theorem small {Z : Matrix σ σ ℂ} (h : Zᵀ = Z) (hz : ‖Z‖ < 1) (i : σ) :
    Tendsto (fun k => down i (normalized Z k) -
      combine Z i (fun j => up j (normalized Z k))) atTop (𝓝 0) := by
  let r (k : ℕ) (j : σ) :=
    down j (partialState Z k) - combine Z j (fun l => up l (partialState Z k))
  have t : Tendsto (fun k => Real.sqrt (∑ j, ‖r k j‖^2)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using (boundaryLimit h hz).sqrt
  apply squeeze_zero_norm _ t
  intro k
  let c : ℂ := (‖partialState Z k‖⁻¹ : ℝ)
  have e : down i (normalized Z k) - combine Z i (fun j => up j (normalized Z k)) =
      c • r k i := by
    unfold normalized r combine c
    simp only [smul_sub, Finset.smul_sum, map_smul, smul_comm (Z _ _)]
  have p : ‖c‖ ≤ 1 := by
    rw [show ‖c‖ = ‖(‖partialState Z k‖⁻¹ : ℝ)‖ from norm_real _, Real.norm_of_nonneg
      (by positivity)]
    exact inv_le_one_of_one_le₀ (lowerNorm Z k)
  rw [e, norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) p).trans
    (Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun j => ‖r k j‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)))

variable {β γ : Type} [Fintype β] [Fintype γ]

def act (M : Matrix α β ℂ) (v : β → Vec σ) (i : α) := ∑ j, M i j • v j

omit [DecidableEq α] [Fintype α] in
theorem actMul (M : Matrix α β ℂ) (B : Matrix β γ ℂ) (v : γ → Vec σ) (i : α) :
    act M (act B v) i = act (M * B) v i := by
  simp only [act, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]

omit [DecidableEq α] [Fintype α] in
theorem fields (A : Matrix α σ ℂ) (v : Vec σ) (i : α) :
    field A i v = act A (fun j => up j v) i + act (conjugate A) (fun j => down j v) i := by
  rw [fieldSum]
  simp only [act, fieldApply, Finset.sum_add_distrib, conjugateEntry]

omit [DecidableEq α] in
theorem cancel {M : Matrix α α ℂ} {Z : Matrix σ σ ℂ}
    (e : M * (A + conjugate A * Z) = 0) (v : Vec σ) (i : α) :
    act M (fun a => field A a v) i =
      act (M * conjugate A) (fun j => down j v - combine Z j (fun l => up l v)) i := by
  have ad (a b : α → Vec σ) : act M (fun i => a i + b i) i = act M a i + act M b i := by
    simp only [act, smul_add, Finset.sum_add_distrib]
  have sb (a b : σ → Vec σ) : act (M * conjugate A) (fun i => a i - b i) i =
      act (M * conjugate A) a i - act (M * conjugate A) b i := by
    simp only [act, smul_sub, Finset.sum_sub_distrib]
  have q : M*A = -(M*conjugate A*Z) := by
    rw [Matrix.mul_add, ← Matrix.mul_assoc] at e
    exact eq_neg_of_add_eq_zero_left e
  simp_rw [fields]
  change _ = act (M * conjugate A) (fun j => down j v - act Z (fun l => up l v) j) i
  rw [ad, sb, actMul, actMul, actMul, q]
  simp only [act, Matrix.neg_apply, neg_smul, Finset.sum_neg_distrib]
  abel

def squeezed (D : Matrix α α ℂ) (A : Matrix α σ ℂ) := normalized (coefficient D A)

theorem vanishing (hp : D.PosSemidef) (hs : Dᵀ = D) (p : D*J*D = J)
    (tr : Jᵀ = -J) (jj : J*J = -1)
    (ha : Aᴴ * A = (2:ℂ) • (1 : Matrix σ σ ℂ)) (h : A * Aᴴ = 1 - I • J) (i : α) :
    Tendsto (fun k => act (1 + I • (D*J)) (fun j => field A j (squeezed D A k)) i)
      atTop (𝓝 0) := by
  have s := small (symmetricCoefficient hs A) (contraction (invertibleCov hp p jj) ha)
  simp_rw [cancel (nullEquation hp p tr ha h)]
  let M := (1 + I • (D*J)) * conjugate A
  simpa [act, squeezed, M] using tendsto_finsetSum Finset.univ
    (fun j _ => (s j).const_smul (M i j))

end Gravity.ClockBoson
