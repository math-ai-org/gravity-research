module
public import Mathlib.Analysis.Normed.Group.Tannery
public import Gravity.ClockOccupation

/-! Second moments on the occupation basis. A finite mean occupation
controls creation and annihilation on the same vector, even for pairs
of different modes. Truncation always precedes applying the operators. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockTruncation
open Filter Topology Function

abbrev Index (σ : Type) := σ → ℕ

variable {σ : Type} [DecidableEq σ] [Fintype σ]

def weight (n : Index σ) : ℝ := 1 + ∑ i, (n i : ℝ)

omit [DecidableEq σ] in
theorem component (n : Index σ) (i : σ) : (n i : ℝ) + 1 ≤ weight n := by
  rw [weight, add_comm]
  exact add_le_add_right (Finset.single_le_sum (f := fun j => (n j : ℝ))
    (fun _ _ => by positivity) (Finset.mem_univ i)) _

structure Shift (σ : Type) [Fintype σ] where
  src : Index σ → Index σ
  amp : Index σ → ℂ
  inj : Set.InjOn src {n | amp n ≠ 0}
  bound : ∀ n, ‖amp n‖ ^ 2 ≤ weight (src n)

def create (i : σ) : Shift σ where
  src n := update n i (n i - 1)
  amp n := Real.sqrt (n i)
  inj := by
    intro n hn m hm e
    have pn : n i ≠ 0 := fun z => hn (by simp [z])
    have pm : m i ≠ 0 := fun z => hm (by simp [z])
    funext j
    have a := congrFun e j
    by_cases h : j = i
    · subst j; simp at a; omega
    · simpa [h] using a
  bound n := by
    apply le_trans _ (component _ i)
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (by positivity), update_self]
    exact_mod_cast (show n i ≤ n i - 1 + 1 by omega)

def annihilate (i : σ) : Shift σ where
  src n := update n i (n i + 1)
  amp n := Real.sqrt ((n i:ℝ) + 1)
  inj := by
    intro n _ m _ e
    funext j
    have a := congrFun e j
    by_cases h : j = i
    · subst j; simpa using a
    · simpa [h] using a
  bound n := by
    apply le_trans _ (component _ i)
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (by positivity), update_self, Nat.cast_add, Nat.cast_one]
    linarith

def identity : Shift σ where
  src := id
  amp _ := 1
  inj := Set.injOn_id _
  bound n := by simp [weight]; positivity

def applyShift (A : Shift σ) (v : Index σ → ℂ) (n : Index σ) := A.amp n * v (A.src n)

def cutoff (s : Finset (Index σ)) (v : Index σ → ℂ) (n : Index σ) :=
  if n ∈ s then v n else 0

omit [DecidableEq σ] in
theorem squareSum (A : Shift σ) (v : Index σ → ℂ)
    (mean : Summable (fun n => weight n * ‖v n‖^2)) :
    Summable (fun n => ‖applyShift A v n‖^2) := by
  have h := summable_subtype_iff_indicator (s := {n | A.amp n ≠ 0})
    (f := fun n => weight (A.src n) * ‖v (A.src n)‖^2) |>.mp (mean.comp_injective A.inj.injective)
  refine Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => ?_) h
  by_cases p : A.amp n = 0
  · simp [applyShift, p]
  · rw [Set.indicator_of_mem (show n ∈ {n | A.amp n ≠ 0} from p), applyShift, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (A.bound n) (sq_nonneg _)

def moment (A B : Shift σ) (v : Index σ → ℂ) :=
  ∑' n, star (applyShift A v n) * applyShift B v n

omit [DecidableEq σ] in
theorem moments (A B : Shift σ) (v : Index σ → ℂ)
    (unit : HasSum (fun n => ‖v n‖^2) 1)
    (mean : Summable (fun n => weight n * ‖v n‖^2)) :
    Tendsto (fun s : Finset (Index σ) => moment A B (cutoff s v) /
      ((∑ n ∈ s, ‖v n‖^2 : ℝ) : ℂ)) atTop (𝓝 (moment A B v)) := by
  have h : Tendsto (fun s => moment A B (cutoff s v)) atTop (𝓝 (moment A B v)) := by
    refine tendsto_tsum_of_dominated_convergence ((squareSum A v mean).add (squareSum B v mean))
      (fun n => ?_) (Eventually.of_forall fun s n => ?_)
    · apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop ({A.src n, B.src n} : Finset (Index σ))] with s hs
      have a : A.src n ∈ s := hs (by simp)
      have b : B.src n ∈ s := hs (by simp)
      simp [applyShift, cutoff, a, b]
    · rw [norm_mul, norm_star]
      have bd (D : Shift σ) : ‖applyShift D (cutoff s v) n‖ ≤ ‖applyShift D v n‖ := by
        by_cases p : D.src n ∈ s <;> simp [applyShift, cutoff, p]; positivity
      apply (mul_le_mul (bd A) (bd B) (norm_nonneg _) (norm_nonneg _)).trans
      nlinarith [sq_nonneg (‖applyShift A v n‖ - ‖applyShift B v n‖),
        sq_nonneg ‖applyShift A v n‖, sq_nonneg ‖applyShift B v n‖]
  have t : Tendsto (fun s : Finset (Index σ) => ∑ n ∈ s, ‖v n‖^2) atTop (𝓝 1) := unit
  have tc := (Complex.continuous_ofReal.tendsto _).comp t
  simpa [Function.comp_def] using! h.div tc (by norm_num)

omit [DecidableEq σ] in
/-- Every finite linear combination of first and second moments, in
particular the joint trace cost, uses one normalized truncation. -/
theorem finiteCost {ι : Type} [Fintype ι] (A B : ι → Shift σ) (c : ι → ℂ)
    (v : Index σ → ℂ) (unit : HasSum (fun n => ‖v n‖^2) 1)
    (mean : Summable (fun n => weight n * ‖v n‖^2)) :
    Tendsto (fun s : Finset (Index σ) => ∑ i, c i * (moment (A i) (B i) (cutoff s v) /
      ((∑ n ∈ s, ‖v n‖^2 : ℝ) : ℂ))) atTop (𝓝 (∑ i, c i * moment (A i) (B i) v)) :=
  tendsto_finsetSum _ fun i _ => (moments (A i) (B i) v unit mean).const_mul _

end Gravity.ClockTruncation
