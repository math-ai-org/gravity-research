module
public import Gravity.SpinMatch

noncomputable section
@[expose] public section
namespace Gravity.SpinRecord
open SpinSigns Filter Set
open scoped Topology ComplexInnerProductSpace ComplexConjugate ContDiff

variable {V : Type} [Fintype V] [DecidableEq V]

open SpinMatch SpinRows
variable (S : Steps V)

def dot (f g : Record V → ℝ) := ∑ r, prob S r * (f r * g r)
def X (i : V) (r : Record V) := sign (x r i)
def Y (l : Edge V) (r : Record V) := sign r.1 * sign (y r l)
def test {α : Type} [Fintype α] (x : α → Record V → ℝ) (f : α → ℝ) (r : Record V) :=
  ∑ i, f i * x i r

theorem linear {α β : Type} [Fintype α] [Fintype β]
    (x : α → Record V → ℝ) (y : β → Record V → ℝ) (f : α → ℝ) (g : β → ℝ) :
    dot S (test x f) (test y g) = ∑ i, f i * ∑ j, g j * dot S (x i) (y j) := by
  have h (r : Record V) : prob S r * (test x f r * test y g r) =
      ∑ i, ∑ j, f i * (g j * (prob S r * (x i r * y j r))) := by
    rw [test,test,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Finset.mul_sum,Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
  rw [dot]
  simp only [h]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Finset.sum_comm]
    simp only [dot,Finset.mul_sum]

theorem xx (f g : V → ℝ) : dot S (test X f) (test X g) = f ⬝ᵥ g := by
  have e (i j : V) : dot S (X i) (X j) = if i = j then 1 else 0 := vertices S i j
  simp [linear,e,dotProduct]

theorem yy (f g : Edge V → ℝ) : dot S (test Y f) (test Y g) = f ⬝ᵥ g := by
  have e (i j : Edge V) : dot S (Y i) (Y j) = if i = j then 1 else 0 := by
    refine Eq.trans ?_ (edges S i j)
    apply Finset.sum_congr rfl
    intro r _
    rw [Y,Y,mul_mul_mul_comm,square,one_mul]
  simp [linear,e,dotProduct]

theorem xy (f : V → ℝ) (g : Edge V → ℝ) :
    dot S (test X f) (test Y g) =
      1/48 * (∑ l, g l * (f l.2 - f (S l.1 l.2))) := by
  have e (i : V) (l : Edge V) : dot S (X i) (Y l) = 1/48 * incidence S i l := by
    refine Eq.trans ?_ (cross S i l)
    exact Finset.sum_congr rfl fun r _ => by unfold X Y;ring
  rw [linear]
  simp only [e,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  have w : (∑ i, f i * incidence S i l) = f l.2 - f (S l.1 l.2) := by
    simp [incidence,mul_sub,mul_ite,Finset.sum_sub_distrib]
  rw [← w,Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

abbrev Basis (V : Type) := Record V × Bool

def amplitude (r : Record V) (b : Bool) :=
  Real.sqrt (prob S r / 2) * (if b then sign r.1 else 1)

def ref : Row (Basis V) := WithLp.toLp 2 fun z => (amplitude S z.1 z.2 : ℂ)

def marked (f : Record V → ℝ) : Row (Basis V) :=
  WithLp.toLp 2 fun z => (↑(f z.1 * sign z.2 * amplitude S z.1 z.2) : ℂ)

omit [DecidableEq V] in
theorem squareAmp (r : Record V) (b : Bool) :
    amplitude S r b * amplitude S r b = prob S r / 2 := by
  rw [amplitude,mul_mul_mul_comm,Real.mul_self_sqrt (div_nonneg (positive S r) (by norm_num))]
  cases b <;> simp [square]

theorem reference : ⟪ref S,ref S⟫ = 1 := by
  rw [PiLp.inner_apply,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,RCLike.inner_apply,
    ref,Complex.conj_ofReal,← Complex.ofReal_mul,squareAmp,
    add_halves,← Complex.ofReal_sum,SpinMatch.normalized,Complex.ofReal_one]

theorem orthogonal (f : Record V → ℝ) : ⟪ref S,marked S f⟫ = 0 := by
  rw [PiLp.inner_apply,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,RCLike.inner_apply,ref,
    marked,Complex.conj_ofReal,← Complex.ofReal_mul,mul_assoc,squareAmp,
    ← Complex.ofReal_add]
  apply Finset.sum_eq_zero
  intro r _
  simp [sign]

theorem gram (f g : Record V → ℝ) : ⟪marked S f,marked S g⟫ = (dot S f g : ℂ) := by
  have e (r : Record V) (b : Bool) :
      g r * sign b * amplitude S r b * (f r * sign b * amplitude S r b) =
        prob S r * (f r * g r)/2 := by
    rw [mul_mul_mul_comm,mul_mul_mul_comm (g r) (sign b),square,squareAmp];ring
  rw [PiLp.inner_apply,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,RCLike.inner_apply,marked,
    Complex.conj_ofReal,← Complex.ofReal_mul,e,
    add_halves,← Complex.ofReal_sum,dot]

end Gravity.SpinRecord
