module
public import Gravity.SpinRows

noncomputable section
@[expose] public section
namespace Gravity.SpinSigns
open Filter Set
open scoped Topology ComplexInnerProductSpace ComplexConjugate ContDiff

variable {σ : Type} [Fintype σ]

/-! Conditional product laws on finite records of signs. -/
def sign (b : Bool) : ℝ := if b then -1 else 1
def coin (m : ℝ) (b : Bool) := (1 + m * sign b) / 2
def law (m : σ → ℝ) (x : σ → Bool) := ∏ i, coin (m i) (x i)
variable [DecidableEq σ]
def E (m : σ → ℝ) (f : (σ → Bool) → ℝ) := ∑ x, law m x * f x

theorem square (b : Bool) : sign b * sign b = 1 := by cases b <;> norm_num [sign]

omit [DecidableEq σ] in
theorem nonneg {m : σ → ℝ} (a : ∀ i, |m i| ≤ 1) (x : σ → Bool) : 0 ≤ law m x := by
  apply Finset.prod_nonneg
  intro i _
  obtain ⟨p,q⟩ := abs_le.mp (a i)
  cases h : x i <;> simp [coin,sign] <;> linarith

variable (m : σ → ℝ)
theorem sum (m : ℝ) : (∑ b, coin m b) = 1 := by rw [Fintype.sum_bool]; simp [coin,sign]; ring
theorem mean (m : ℝ) : (∑ b, coin m b * sign b) = m := by
  rw [Fintype.sum_bool];simp [coin,sign];ring
theorem normalized : (∑ x, law m x) = 1 := by
  classical
  unfold law
  rw [← Fintype.prod_sum (fun i b => coin (m i) b)]
  simp only [sum,Finset.prod_const_one]

theorem const (c : ℝ) : E m (fun _ => c) = c := by rw [E,← Finset.sum_mul,normalized,one_mul]
theorem mul (b : ℝ) (f : (σ → Bool) → ℝ) :
    E m (fun x => b * f x) = b * E m f := by
  simp only [E,Finset.mul_sum,mul_left_comm b]

def pick (i j : σ) (b : Bool) := if i = j then sign b else 1
theorem first (i : σ) : E m (fun x => sign (x i)) = m i := by
  have e := Fintype.prod_sum (fun j b => coin (m j) b * pick i j b)
  have g (j : σ) : (∑ b, coin (m j) b * pick i j b) = if i = j then m j else 1 := by
    by_cases h : i = j <;> simp only [pick,h,ite_true,ite_false,mul_one,mean,sum]
  simp only [g] at e
  simp only [Finset.prod_mul_distrib,pick,Fintype.prod_ite_eq] at e
  exact e.symm

theorem second (i j : σ) : E m (fun x => sign (x i) * sign (x j)) =
    if i = j then 1 else m i * m j := by
  by_cases h : i = j
  · simp only [h,square,const,ite_true]
  have e := Fintype.prod_sum (fun k b => coin (m k) b * (pick i k b * pick j k b))
  have g (k : σ) : (∑ b, coin (m k) b * (pick i k b * pick j k b)) =
      (if i = k then m k else 1) * (if j = k then m k else 1) := by
    by_cases a : i = k
    · subst k; simp only [pick,Ne.symm h,ite_true,ite_false,mul_one,mean]
    by_cases b : j = k <;> simp only [pick,a,b,ite_true,ite_false,mul_one,one_mul,mean,sum]
  simp only [g] at e
  simp only [Finset.prod_mul_distrib,pick,Fintype.prod_ite_eq] at e
  simp only [h,ite_false]
  exact e.symm

theorem covariance (i j : σ) : E (0 : σ → ℝ) (fun x => sign (x i) * sign (x j)) =
    if i = j then 1 else 0 := by simp [second]

end Gravity.SpinSigns
