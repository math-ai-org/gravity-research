module
public import Gravity.ClockNormalTransform

/-! A change of coordinates with second derivative minus the
connection kills Γ at the base point. Differentiating the change of
coordinates gives two product terms, besides a free third derivative. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff
open Jet (smooth adjoint partialGrad partialHess evaluate Triple Second)

namespace Potential
open Jet (Spatial firstJet secondJet hessianJet gradientJet)
namespace Normal
open Jet (Triple Quad)
variable {u : X} {p : Site}

def compatible (p : Site) :=
  (∀ i, sym (p.2.1.1 i)) ∧ ∀ i j, sym (p.2.2.1 i j)

def Γ (p : Site) := Jet.christ (upper p.1) p.2.1.1

def Hess (p : Site) (i j : I) := p.2.2.2 j i - ∑ a, Γ p a i j * p.2.1.2 a

def connection (p : Site) (k a i j : I) :=
  Jet.christD (upper p.1) p.2.1.1 p.2.2.1 k a i j -
    ∑ b, (Γ p b k i * Γ p a b j + Γ p b k j * Γ p a i b)

def ricci (p : Site) := Jet.curv (upper p.1) p.2.1.1 p.2.2.1

theorem gammaSym (s : compatible p) (a i j : I) : Γ p a i j = Γ p a j i := by
  unfold Γ Jet.christ
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Jet.lower,Jet.lower,s.1 b i j,add_comm]

theorem connectionSym (s : compatible p) (k a i j : I) :
    connection p k a i j = connection p k a j i := by
  have l (b : I) : Jet.lower p.2.1.1 b i j = Jet.lower p.2.1.1 b j i := by
    rw [Jet.lower,Jet.lower,s.1 b i j,add_comm]
  have m (b : I) : Jet.lower (p.2.2.1 k) b i j = Jet.lower (p.2.2.1 k) b j i := by
    rw [Jet.lower,Jet.lower,s.2 k b i j,add_comm]
  simp only [connection,Jet.christD,Jet.christ,l,m]
  congr 1
  exact Finset.sum_congr rfl fun b _ => by rw [gammaSym s a b j,gammaSym s a b i,add_comm]

theorem normalRicci (s : compatible p) (i j : I) :
    ∑ a, (connection p a a i j - connection p j a i a) = ricci p i j := by
  have e (a : I) : connection p a a i j - connection p j a i a =
      Jet.christD (upper p.1) p.2.1.1 p.2.2.1 a a i j -
        Jet.christD (upper p.1) p.2.1.1 p.2.2.1 j a i a +
        ∑ b, (Γ p b i j * Γ p a b a - Γ p b i a * Γ p a j b) := by
    rw [connection,connection,sub_sub_sub_comm,← Finset.sum_sub_distrib,sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [gammaSym s b a i,gammaSym s a b j,gammaSym s b j i,gammaSym s b a j]
    ring
  simp only [e,ricci,Jet.curv,Finset.sum_add_distrib]
  exact congrArg (_ + ·) (Finset.sum_comm (f := fun a b =>
    Γ p b i j * Γ p a b a - Γ p b i a * Γ p a j b))

theorem fourSym (s : compatible p) (r : Basis p.1) (k a i j : I) :
    r.four (connection p) k a i j = r.four (connection p) k a j i := by
  unfold Basis.four
  refine Finset.sum_congr rfl fun l _ => congrArg _ (Finset.sum_congr rfl fun b _ => congrArg _ ?_)
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => by
    rw [connectionSym s l b n m,mul_left_comm]

theorem scalarCurvature (s : compatible p) (r : Basis p.1) :
    scalar (r.four (connection p)) = tr (upper p.1) (ricci p) := by
  rw [r.contraction]
  simp_rw [normalRicci s]

end Normal
end Potential
end Gravity.ClockRecursion
