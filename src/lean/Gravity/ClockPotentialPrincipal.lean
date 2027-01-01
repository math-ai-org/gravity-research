module
public import Gravity.ClockPrincipalReading

/-! Principal symbol of bR + eΔφ in arbitrary coordinates. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff
open Jet (smooth adjoint partialGrad partialHess evaluate Triple Second)

namespace Potential
variable (b e : ℝ) (A k : Matrix3) (v : ℝ)

def tr := ∑ i, ∑ j, A i j * k i j

def raised (i j : I) := ∑ p, ∑ q, A i p * A j q * k p q

def principal (i j : I) :=
  2*b * (raised A k i j - tr A k * A i j) + e*v*A i j

def sym (A : Matrix3) := ∀ i j, A i j = A j i

theorem raisedSym (h : sym k) (i j : I) : raised A k i j = raised A k j i := by
  unfold raised
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
    rw [h q p,mul_comm (A i q)]

theorem principalSym (s : sym A) (h : sym k) : sym (principal b e A k v) := by
  intro i j
  rw [principal,principal,s i j,raisedSym A k h i j]

theorem principalComponent (s : sym A) (h : sym k) (i j : I) :
    -Jet.leading b e A (Jet.secondJet k v (Jet.hessianJet i j)) =
      principal b e A k v i j := by
  simp only [Jet.leading,Jet.christ,Jet.lower,Jet.secondJet,Jet.hessianJet,Jet.gradientJet,
    Pi.smul_apply,smul_eq_mul,Pi.single_apply,ite_apply,ite_mul,mul_ite,
    mul_one,one_mul,mul_zero,zero_mul,Pi.zero_apply,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,Finset.mul_sum,mul_sub,mul_add,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]
  simp
  have sa (p q : I) := s p q
  have sk (p q : I) := h p q
  simp only [principal,raised,tr,Fin.sum_univ_three,sa,sk]
  ring

end Potential
end Gravity.ClockRecursion
