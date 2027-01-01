module
public import Gravity.ClockObservables

/-! Sharp trace lower bound with the actual commutator divided by iJ. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockExperiment
open SpinRows SpinWave SpinFourier ClockBoson ClockPackets ClockSymbol
open Set Filter Topology
open scoped ComplexInnerProductSpace ComplexConjugate
variable {σ ι P : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι]
  [TopologicalSpace P] (W : Device σ ι P) (u : Family σ) (J : ℕ) (t : ℝ) (p : P)

variable {E α : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem antisymmetry (A B : Op E) (a : A.toLinearMap.IsSymmetric)
    (b : B.toLinearMap.IsSymmetric) (v : E) :
    ⟪v,(A*B-B*A) v⟫ =
      ⟪horizontal v (A v),horizontal v (B v)⟫ - ⟪horizontal v (B v),horizontal v (A v)⟫ := by
  have ea : conj ⟪v,A v⟫ = ⟪v,A v⟫ := (inner_conj_symm _ _).trans (a v v)
  have eb : conj ⟪v,B v⟫ = ⟪v,B v⟫ := (inner_conj_symm _ _).trans (b v v)
  have p : ⟪A v,v⟫ = ⟪v,A v⟫ := a v v
  have q : ⟪B v,v⟫ = ⟪v,B v⟫ := b v v
  change ⟪v,A (B v) - B (A v)⟫ = _
  simp only [horizontalApply,inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,
    p,q,ea,eb,show ⟪v,A (B v)⟫ = ⟪A v,B v⟫ from (a v _).symm,
    show ⟪v,B (A v)⟫ = ⟪B v,A v⟫ from (b v _).symm]
  ring

def brackets (D : α → Op E) (v : E) : Matrix α α ℂ :=
  fun i j => ⟪v,(D i * D j - D j * D i) v⟫ / (Complex.I * J)

variable [Fintype α] [DecidableEq α]
theorem bound [CompleteSpace E] (D : α → Op E) (self : ∀ i, IsSelfAdjoint (D i)) (v : E) :
    2 * ClockTrace.norm₁ (brackets J D v) ≤ ∑ i, 4 * strength (D i) v J ^ 2 := by
  let w (i : α) := (Real.sqrt J)⁻¹ • horizontal v (D i v)
  have k (i : α) : ‖w i‖ = strength (D i) v J := by
    rw [strength,div_eq_inv_mul]
    simp only [w,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  simp_rw [← k]
  apply ClockHilbert.tangents
  intro i j
  have sq : ((Real.sqrt J:ℂ)⁻¹) * (Real.sqrt J:ℂ)⁻¹ = (J:ℂ)⁻¹ := by
    rw [← mul_inv,← Complex.ofReal_mul,Real.mul_self_sqrt (Nat.cast_nonneg J)]
    simp
  simp only [brackets,antisymmetry _ _ (self i).isSymmetric (self j).isSymmetric,w,
    ← Complex.coe_smul,inner_smul_left,inner_smul_right,
    Complex.ofReal_inv,map_inv₀,Complex.conj_ofReal,← mul_assoc,sq]
  rw [div_eq_mul_inv,mul_inv,← mul_assoc,mul_comm Complex.I, mul_assoc,
    mul_inv_cancel_left₀ Complex.I_ne_zero]
  ring

theorem measuredBound (f : α → P) :
    2 * ClockTrace.norm₁ (brackets J (fun i => observable W J (f i))
      (ClockDecode.evolved W u J t)) ≤ ∑ i, information W u J t (f i) := by
  simp_rw [quantum]
  exact bound J _ (fun i => observableSelf W J (f i)) _

end Gravity.ClockExperiment
