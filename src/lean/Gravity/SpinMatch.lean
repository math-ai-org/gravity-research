module
public import Gravity.SpinSigns

noncomputable section
@[expose] public section
namespace Gravity.SpinMatch
open SpinSigns Filter Set
open scoped Topology ComplexInnerProductSpace ComplexConjugate ContDiff

variable {V : Type} [Fintype V] [DecidableEq V]

/-! Conditional law of the signs in (A.1). The six matchings
carry weight 1/12 each and the independent branch has weight 1/2. -/
abbrev Axis := Fin 3
abbrev Edge (V : Type) := Axis × V
abbrev Choice := Option (Axis × Bool)
abbrev Record (V : Type) := Bool × Choice × (V → Bool) × (Edge V → Bool)
abbrev Steps (V : Type) := Axis → (V ≃ V)

def weight : Choice → ℝ
  | none => 1/2
  | some _ => 1/12

def vertex (S : Steps V) (d : Bool) (l : Edge V) := if d then S l.1 l.2 else l.2

def bias (S : Steps V) (a : Bool) (r : Choice) (v : V → Bool) (l : Edge V) :=
  match r with
  | none => 0
  | some (i,d) => if l.1 = i then
      (1/4 : ℝ) * sign d * sign a * sign (v (vertex S d l)) else 0

variable (S : Steps V) (a : Bool) (r : Choice)
def prob (x : Record V) :=
  1/2 * weight x.2.1 * law 0 x.2.2.1 * law (bias S x.1 x.2.1 x.2.2.1) x.2.2.2

def cond (f : (V → Bool) → (Edge V → Bool) → ℝ) :=
  E (0:V → ℝ) fun v => E (bias S a r v) (f v)

omit [Fintype V] [DecidableEq V] in
theorem equation (i : Axis) (d : Bool) (v : V → Bool) (l : Edge V)
    (h : l.1 = i) (u : Bool) :
    (1/2 : ℝ) * coin (bias S a (some (i,d)) v l) u =
      1/4 * (1 + 12*(1/48) * sign d * sign a * sign (v (vertex S d l)) * sign u) := by
  simp only [bias,h,ite_true,coin]
  ring

omit [Fintype V] [DecidableEq V] in
theorem bounded (v : V → Bool) (l : Edge V) : |bias S a r v l| ≤ 1 := by
  have e (b : Bool) : |sign b| = 1 := by cases b <;> norm_num [sign]
  rcases r with _|⟨i,d⟩
  · norm_num [bias]
  by_cases h : l.1 = i <;> norm_num [bias,h,abs_mul,e]

omit [DecidableEq V] in
theorem positive (x : Record V) : 0 ≤ prob S x := by
  have w : 0 ≤ weight x.2.1 := by cases x.2.1 <;> norm_num [weight]
  exact mul_nonneg (mul_nonneg (by positivity)
    (nonneg (m := 0) (fun _ => by simp) _)) (nonneg (bounded _ _ _ _) _)

theorem expand (f : Record V → ℝ) :
    (∑ x, prob S x * f x) = ∑ a, ∑ r, 1/2 * weight r *
      cond S a r (fun v u => f (a,r,v,u)) := by
  simp only [Fintype.sum_prod_type,prob,cond,E,Finset.mul_sum,mul_assoc]

theorem mix (f : Record V → ℝ) (v : ℝ)
    (h : ∀ a r, cond S a r (fun i j => f (a,r,i,j)) = v) :
    (∑ x, prob S x * f x) = v := by
  rw [expand]
  simp only [h,Fintype.sum_option,weight,
    Finset.sum_const,Finset.card_univ,Axis]
  norm_num
  ring

theorem normalized : (∑ x, prob S x) = 1 := by
  simpa only [mul_one] using mix S (fun _ => 1) 1 (fun _ _ => by simp only [cond,const])

def x (r : Record V) := r.2.2.1
def y (r : Record V) := r.2.2.2

theorem vertices (i j : V) :
    (∑ r, prob S r * (sign (x r i) * sign (x r j))) = if i = j then 1 else 0 := by
  apply mix
  intro a r
  simp only [x,cond,const,covariance]

omit [Fintype V] [DecidableEq V] in
theorem distinct {l k : Edge V} (e : l ≠ k) (d : Bool) (h : l.1 = k.1) :
    vertex S d l ≠ vertex S d k := by
  intro w
  apply e
  apply Prod.ext h
  unfold vertex at w
  rw [h] at w
  cases d
  · exact w
  exact (S k.1).injective w

theorem uncorrelated {l k : Edge V} (e : l ≠ k) :
    E 0 (fun v => bias S a r v l * bias S a r v k) = 0 := by
  rcases r with _|⟨i,d⟩
  · simp only [bias,mul_zero,const]
  by_cases h : l.1 = i
  · by_cases b : k.1 = i
    · have t := distinct S e d (h.trans b.symm)
      simp only [bias,h,b,ite_true,mul_mul_mul_comm (1/4 * sign d * sign a)
        (sign _) (1/4 * sign d * sign a),SpinSigns.mul,covariance,t,ite_false,mul_zero]
    simp only [bias,b,ite_false,mul_zero,const]
  simp only [bias,h,ite_false,zero_mul,const]

theorem edges (i j : Edge V) :
    (∑ r, prob S r * (sign (y r i) * sign (y r j))) = if i = j then 1 else 0 := by
  apply mix
  intro a r
  simp only [y,cond,SpinSigns.second]
  by_cases e : i = j
  · simp only [e,ite_true,const]
  simp only [e,ite_false,uncorrelated S a r e]


def incidence (i : V) (l : Edge V) : ℝ :=
  (if i = l.2 then 1 else 0) - (if i = S l.1 l.2 then 1 else 0)

theorem matched (i : V) (l : Edge V) (j : Axis) (d : Bool) :
    cond S a (some (j,d)) (fun v u => sign a * sign (v i) * sign (u l)) =
      if l.1 = j then 1/4 * sign d * (if i = vertex S d l then 1 else 0) else 0 := by
  simp only [cond,SpinSigns.mul,first,bias]
  by_cases e : l.1 = j
  · have f (v : V → Bool) : sign a * sign (v i) *
        (1/4 * sign d * sign a * sign (v (vertex S d l))) =
        1/4 * sign d * (sign (v i) * sign (v (vertex S d l))) := by
      linear_combination (1/4 * sign d * sign (v i) * sign (v (vertex S d l))) * square a
    simp only [ite_eq_left e,f,SpinSigns.mul,covariance]
  simp only [e,ite_false,mul_zero,const]

theorem cross (i : V) (l : Edge V) :
    (∑ r, prob S r * (sign r.1 * sign (x r i) * sign (y r l))) =
      1/48 * incidence S i l := by
  have z (a : Bool) : cond S a none (fun v u => sign a * sign (v i) * sign (u l)) = 0 := by
    simp only [cond,SpinSigns.mul,first,bias,mul_zero,const]
  rw [expand]
  simp only [x,y,Fintype.sum_option,z,Fintype.sum_prod_type,matched,weight,mul_zero,zero_add,
    Fintype.sum_bool,mul_ite,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  simp only [incidence,vertex,sign,Bool.false_eq_true,ite_true,ite_false]
  split_ifs <;> ring

end Gravity.SpinMatch
