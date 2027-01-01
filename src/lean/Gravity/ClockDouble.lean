module
public import Gravity.ClockNecessity

/-! Fourth moments for independent, not necessarily identical copies.
A copy may contain several entangled rows. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockReadout
open SpinWave SpinFourier SpinRows Set Filter Topology ClockSymbol
open scoped ComplexInnerProductSpace ComplexConjugate

variable {σ ι : Type} [Fintype σ] {N : ℕ}

theorem tensorUnit {q : Fin N → Row σ} (h : ∀ i, ‖q i‖ = 1) : ‖tensor q‖ = 1 := by
  have e := congrArg Complex.re (factor q q)
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  simpa [inner_self_eq_norm_sq_to_K,h,sq,← Complex.ofReal_mul] using e

def double (q : Fin N → Row σ) (A B : Op (Row σ)) (i j : Fin N) :=
  site i (centeredRow A (q i)) (insert q B j)

theorem doubleValue (q : Fin N → Row σ) (A B : Op (Row σ)) {i j : Fin N} (ne : i ≠ j) :
    double q A B i j = tensor
      (Function.update (Function.update q j (centeredRow B (q j) (q j))) i
        (centeredRow A (q i) (q i))) := by
  rw [double,insert,siteTensor,siteTensor,Function.update_of_ne ne]

theorem cross {q : Fin N → Row σ} (unit : ∀ i, ‖q i‖ = 1) {A B : Op (Row σ)}
    (a : IsSelfAdjoint A) (b : IsSelfAdjoint B)
    {i j k l : Fin N} (ij : i ≠ j) (kl : k ≠ l)
    (ne : (k ≠ i ∧ k ≠ j) ∨ (l ≠ i ∧ l ≠ j)) :
    ⟪double q A B i j,double q A B k l⟫ = 0 := by
  rw [doubleValue _ _ _ ij,doubleValue _ _ _ kl,factor]
  rcases ne with ⟨ki,kj⟩ | ⟨li,lj⟩
  · apply Finset.prod_eq_zero (Finset.mem_univ k)
    rw [Function.update_of_ne ki,Function.update_of_ne kj,Function.update_self]
    exact perpendicular a (unit k)
  apply Finset.prod_eq_zero (Finset.mem_univ l)
  rw [Function.update_of_ne li,Function.update_of_ne lj,
    Function.update_of_ne kl.symm,Function.update_self]
  exact perpendicular b (unit l)

variable [Nonempty σ]

theorem siteBound {q : Fin N → Row σ} (unit : ∀ i, ‖q i‖ = 1) (A : Op (Row σ))
    (j : Fin N) : ‖site j (centeredRow A (q j))‖ ≤ 2*‖A‖ := by
  apply (siteNorm _ _).trans
  unfold centeredRow
  apply (norm_sub_le ..).trans
  rw [norm_smul,Real.norm_eq_abs,two_mul]
  exact add_le_add le_rfl ((mul_le_of_le_one_right (abs_nonneg _) (le_of_eq (by rw [norm_one]))).trans
    (expectBound (unit j) A))

theorem doubleBound {q : Fin N → Row σ} (unit : ∀ i, ‖q i‖ = 1) (A B : Op (Row σ))
    (i j : Fin N) : ‖double q A B i j‖ ≤ 4*‖A‖*‖B‖ := by
  have h (C : Op (Row σ)) (k : Fin N) (v : Many σ N) :
      ‖site k (centeredRow C (q k)) v‖ ≤ 2*‖C‖ * ‖v‖ :=
    ((site k (centeredRow C (q k))).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (siteBound unit C k) (norm_nonneg _))
  apply (h A i (insert q B j)).trans
  apply (mul_le_mul_of_nonneg_left (h B j (tensor q)) (by positivity)).trans
  rw [tensorUnit unit]
  exact le_of_eq (by ring)

theorem triangle {q : Fin N → Row σ} (unit : ∀ i, ‖q i‖ = 1) {A B : Op (Row σ)}
    (a : IsSelfAdjoint A) (b : IsSelfAdjoint B) (r : Fin N → Fin N → Prop) [DecidableRel r]
    (distinct : ∀ i j, r i j → i ≠ j) (asym : ∀ i j, r i j → ¬r j i) :
    ‖∑ i, ∑ j, (if r i j then double q A B i j else 0)‖ ≤ N * (4*‖A‖*‖B‖) := by
  let v := fun t : Fin N × Fin N => if r t.1 t.2 then double q A B t.1 t.2 else 0
  have orth (s t : Fin N × Fin N) (ne : t ≠ s) : ⟪v s,v t⟫ = 0 := by
    rcases s with ⟨i,j⟩
    rcases t with ⟨k,l⟩
    simp only [v]
    split_ifs with p h
    · have ij := distinct _ _ p
      have kl := distinct _ _ h
      apply cross unit a b ij kl
      by_contra! m
      by_cases ki : k = i
      · subst k
        have lj : l = j := m.2 kl.symm
        subst l
        exact ne rfl
      have kj := m.1 ki
      subst k
      by_cases li : l = i
      · subst l
        exact asym i j p h
      exact kl (m.2 li).symm
    all_goals simp
  have e : ‖∑ s, v s‖^2 = ∑ s, ‖v s‖^2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ),sum_inner,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum,Finset.sum_eq_single i,inner_self_eq_norm_sq]
    · exact fun j _ hj => orth i j hj
    · simp
  rw [← Fintype.sum_prod_type']
  apply le_of_sq_le_sq _ (by positivity)
  change ‖∑ s, v s‖^2 ≤ _
  rw [e]
  apply (Finset.sum_le_sum (g := fun _ => (4*‖A‖*‖B‖)^2) ?_).trans
  · simp [sq]
    exact le_of_eq (by ring)
  intro s _
  apply pow_le_pow_left₀ (norm_nonneg _)
  unfold v
  split
  · exact doubleBound unit A B _ _
  · rw [norm_zero]; positivity

end Gravity.ClockReadout
