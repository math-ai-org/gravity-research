module
public import Gravity.GraphHeat

/-! Orthogonal partner labels. The unused lower triangle is zero.
The reference branch fixes the unobservable common phase. -/
noncomputable section
@[expose] public section
namespace Gravity.GraphState
open GraphLog GraphHeat
open scoped Matrix.Norms.Operator
open scoped ComplexConjugate

abbrev Label (ι : Type) := ι × ι
variable {ι : Type} [Fintype ι] [LinearOrder ι]

def mass (C : Mat ι) (l : Label ι) :=
  if l.1 = l.2 then single C l.1 else if l.1 < l.2 then C l.1 l.2 else 0

def prob (C : Mat ι) (l : Label ι) :=
  if l.1 = l.2 then mass C l else 2 * mass C l

def wave (t : ℝ) := Complex.exp (-(t : ℂ) * Complex.I)

def state (C : Mat ι) (θ : Label ι → ℝ) (x : ι) (l : Label ι) :=
  if x = l.1 ∨ x = l.2 then (Real.sqrt (mass C l) : ℂ) * wave (θ l) else 0

def Valid (C : Mat ι) : Prop := C.IsSymm ∧ C.trace = 1 ∧
  (∀ i, 0 < single C i) ∧ ∀ i j, 0 < C i j

theorem valid {ε : ℝ} (p : 0 < ε) {w : Mat ι} (h : Window (gen ε w))
    (s : w.IsSymm) (a : ∀ i j, i ≠ j → 0 < w i j) : Valid (heat ε w) :=
  ⟨symmetry s ε,unitTrace _ h.1,h.2.2.2,off p h a⟩

theorem unit (t : ℝ) : wave t * conj (wave t) = 1 := by
  rw [wave,← Complex.exp_conj,← Complex.exp_add]
  simp [neg_mul]

variable {C : Mat ι}

theorem pos (c : Valid C) {l : Label ι} (h : l.1 ≤ l.2) : 0 < mass C l := by
  unfold mass
  split
  · exact c.2.2.1 _
  · rw [ite_eq_left (lt_of_le_of_ne h (by assumption))]
    exact c.2.2.2 _ _

theorem nonneg (c : Valid C) (l : Label ι) : 0 ≤ mass C l := by
  rcases le_or_gt l.1 l.2 with h|h
  · exact (pos c h).le
  · simp [mass,h.ne',h.not_gt]

theorem both (c : Valid C) (i j : ι) (d : i ≠ j) :
    mass C (i,j) + mass C (j,i) = C i j := by
  rcases d.lt_or_gt with h|h
  · simp [mass,d,Ne.symm d,h,h.not_gt]
  · simp [mass,d,Ne.symm d,h,h.not_gt,c.1.apply i j]

theorem marginal (c : Valid C) (x y : ι) :
    (∑ l : Label ι, if (x = l.1 ∨ x = l.2) ∧ (y = l.1 ∨ y = l.2)
      then mass C l else 0) = C x y := by
  rw [Fintype.sum_prod_type]
  by_cases d : x = y
  · subst y
    have e (i j : ι) :
        (if (x = i ∨ x = j) ∧ (x = i ∨ x = j) then mass C (i,j) else 0) =
        (if x = i then mass C (i,j) else 0) +
        (if x = j then mass C (i,j) else 0) -
        (if x = i then if x = j then mass C (i,j) else 0 else 0) := by
      by_cases u : x = i <;> by_cases v : x = j <;> simp [u,v]
    simp only [e,Finset.sum_sub_distrib,Finset.sum_add_distrib,
      Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq,
      Finset.mem_univ,ite_true]
    have b (i : ι) : mass C (x,i) + mass C (i,x) =
        C x i + (if x = i then 2 * single C x - C x x else 0) := by
      by_cases a : x = i
      · subst i; simp [mass]; ring
      · simp [a,both c x i a]
    rw [← Finset.sum_add_distrib]
    simp only [b,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    simp [mass,single]
    ring
  · have e (i j : ι) :
        (if (x = i ∨ x = j) ∧ (y = i ∨ y = j) then mass C (i,j) else 0) =
        (if x = i then if y = j then mass C (i,j) else 0 else 0) +
        (if y = i then if x = j then mass C (i,j) else 0 else 0) := by
      by_cases u : x = i
      · subst i; simp [Ne.symm d]
      by_cases v : y = i
      · subst i; simp [d]
      by_cases w : x = j
      · subst j; simp [u,v,Ne.symm d]
      simp [u,v,w]
    simp only [e,Finset.sum_add_distrib,Finset.sum_ite_irrel,Finset.sum_const_zero,
      Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    exact both c x y d

theorem reduction (c : Valid C) (θ : Label ι → ℝ) (x y : ι) :
    ∑ l, state C θ x l * conj (state C θ y l) = (C x y : ℂ) := by
  trans ((∑ l : Label ι, if (x = l.1 ∨ x = l.2) ∧ (y = l.1 ∨ y = l.2)
      then mass C l else 0 : ℝ) : ℂ)
  · rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro l _
    by_cases a : x = l.1 ∨ x = l.2
    · by_cases b : y = l.1 ∨ y = l.2
      · simp only [state,a,b,and_self,ite_true,map_mul,Complex.conj_ofReal]
        rw [mul_mul_mul_comm,unit,mul_one,← Complex.ofReal_mul,Real.mul_self_sqrt (nonneg c l)]
      · simp [state,b]
    · simp [state,a]
  · rw [marginal c]

theorem normalizedState (c : Valid C) (θ : Label ι → ℝ) :
    (∑ x, ∑ l, state C θ x l * conj (state C θ x l)) = 1 := by
  simp only [reduction c,← Complex.ofReal_sum]
  change (C.trace : ℂ) = 1
  rw [c.2.1,Complex.ofReal_one]


theorem branch (c : Valid C) (θ : Label ι → ℝ) (l : Label ι) :
    (∑ i, state C θ i l * conj (state C θ i l)) = (prob C l : ℂ) := by
  have e (i : ι) : state C θ i l * conj (state C θ i l) =
      (if i = l.1 then (mass C l : ℂ) else 0) +
      (if i = l.2 then if l.1 = l.2 then 0 else (mass C l : ℂ) else 0) := by
    have u : ((Real.sqrt (mass C l) : ℂ) * wave (θ l)) *
        conj ((Real.sqrt (mass C l) : ℂ) * wave (θ l)) = (mass C l : ℂ) := by
      rw [map_mul,Complex.conj_ofReal,mul_mul_mul_comm,unit,mul_one,
        ← Complex.ofReal_mul,Real.mul_self_sqrt (nonneg c l)]
    rw [map_mul,Complex.conj_ofReal] at u
    by_cases h : i = l.1
    · subst i; by_cases a : l.1 = l.2 <;> simp [state,u,a]
    by_cases b : i = l.2
    · subst i; simp [state,u,h,Ne.symm h]
    simp [state,h,b]
  simp only [e,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  unfold prob
  split <;> simp [two_mul]

theorem total (c : Valid C) : ∑ l, prob C l = 1 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_one,← normalizedState c 0,Finset.sum_comm (f :=
    fun x l => state C 0 x l * conj (state C 0 x l))]
  simp only [branch c]
end Gravity.GraphState
