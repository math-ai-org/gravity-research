module
public import Gravity.TorusScreen

noncomputable section
@[expose] public section
namespace Gravity.TorusPolarized
open SpinRows SpinChart Filter Set
open scoped Topology ComplexInnerProductSpace ComplexConjugate ContDiff


open TorusScreen
abbrev Form := Fin 3 → Fin 3 → ℝ
def dyad (x y : Vector) : Form := fun i j => x i * y j
def pol (k : Wave) (b : Bool) : Form :=
  let e := basis k false
  let f := basis k true
  fun i j => (if b then dyad e f i j + dyad f e i j
              else dyad e e i j - dyad f f i j) / Real.sqrt 2

theorem symmetry (k : Wave) (b : Bool) (i j : Fin 3) :
    pol k b i j = pol k b j i := by
  cases b <;> simp [pol,dyad] <;> ring

theorem dot (x y : TorusScreen.Vector) : ∑ i, x i * y i = x ⬝ᵥ y := rfl

theorem tr (k : Wave) (b : Bool) : ∑ i, pol k b i i = 0 := by
  cases b <;> simp [pol,dyad,← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    dot,orth]

theorem normalDyad (x : Vector) (k : Wave) (b : Bool) (i : Fin 3) :
    ∑ j, dyad x (basis k b) i j * vector k j = 0 := by
  simp only [dyad,mul_assoc,← Finset.mul_sum,dot,normal,mul_zero]

theorem transverse (k : Wave) (b : Bool) (i : Fin 3) : pol k b i ⬝ᵥ vector k = 0 := by
  cases b <;> simp [dotProduct,pol,div_mul_eq_mul_div,← Finset.sum_div,add_mul,sub_mul,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,normalDyad]

theorem gram (x y u v : Vector) :
    (∑ i, ∑ j, dyad x y i j * dyad u v i j) = (x ⬝ᵥ u) * (y ⬝ᵥ v) := by
  rw [dotProduct,Finset.sum_mul]
  simp only [dyad,dotProduct,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem orthogonal (k : Wave) (b c : Bool) :
    (∑ i, ∑ j, pol k b i j * pol k c i j) = if b = c then 1 else 0 := by
  have h : Real.sqrt 2 * Real.sqrt 2 = 2 := by rw [← sq,Real.sq_sqrt (by norm_num)]
  cases b <;> cases c <;>
    simp [pol,div_mul_div_comm,← Finset.sum_div,add_mul,mul_add,sub_mul,mul_sub,
      Finset.sum_add_distrib,Finset.sum_sub_distrib,gram,orth,h]


open HarmonicDensity HarmonicJets TorusCoordinates

def embed (H : Form) : Value :=
  (Fin.cons 0 (fun i => Fin.cons 0 (H i)),0)

def mode (k : Wave) : Fin 3 → Value :=
  ![embed (pol k false), embed (pol k true), (0,1)]

theorem sym (k : Wave) (b : Fin 3) : Sym (mode k b) := by
  intro i j
  fin_cases b <;> cases i using Fin.cases <;> cases j using Fin.cases <;>
    first | rfl | exact symmetry _ _ _ _

def value (k : Wave) (b : Fin 3) := pack (mode k b)

theorem opposite (k : Wave) (b : Fin 3) : value (-k) b = value k b := by
  simp only [value,mode,pol,TorusScreen.opposite]

theorem spatial (x y : Form) :
    ∑ i, ∑ j, (embed x).1 i j * (embed y).1 i j = ∑ i, ∑ j, x i j * y i j := by
  rw [Fin.sum_univ_succ]
  simp only [embed,Fin.cons_zero,Pi.zero_apply,zero_mul,Finset.sum_const_zero,zero_add,
    Fin.cons_succ]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Fin.sum_univ_succ]
  simp

theorem orthonormal (k : Wave) (b c : Fin 3) :
    (∑ i, value k b i * value k c i) = if b = c then 1 else 0 := by
  rw [← TorusCoordinates.frobenius,value,value,right (sym k b),right (sym k c)]
  fin_cases b <;> fin_cases c <;>
    simp [mode,spatial,orthogonal,show ∀ x, (embed x).2 = 0 from fun _ => rfl]

end Gravity.TorusPolarized
