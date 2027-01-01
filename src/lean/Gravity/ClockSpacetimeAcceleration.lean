module
public import Gravity.ClockSpacetimeTime

/-! Ordinary divergence of the acceleration in the normal Ricci
component, computed from the lapse and the spatial volume. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion.Space
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff Matrix Matrix.Norms.Operator
open Potential
open Jet (smooth Triple Quad)
open Gravity.ClockRecursion.Potential.Normal (Γ ricci compatible gammaSym)

namespace Observer
variable (z : Observer) (s : compatible z.site) (p : z.q.PosDef)

def accelUp (i : I) := ∑ k, z.A i k * z.accel k

def dUp (i : I) :=
  ∑ k, (z.A i k * z.da i k +
    z.accel k * Jet.inverseD (upper z.site.1) z.site.2.1.1 i i k)

include s
theorem inverseDiv (k : I) :
    (∑ i, Jet.inverseD (upper z.site.1) z.site.2.1.1 i i k) +
      (∑ i, z.logD i * z.A i k) =
    -(∑ i, ∑ j, z.A i j * Γ z.site k i j) := by
  have f (i) : Jet.inverseD (upper z.site.1) z.site.2.1.1 i i k =
      Jet.inverseD (upper z.site.1) z.site.2.1.1 i k i := by
    unfold Jet.inverseD
    conv_lhs => rhs; rw [Finset.sum_comm]
    exact congrArg (_ * ·) (Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
      rw [upperSym _ i v,upperSym _ u k,s.1 i v u];ring)
  have e := eq_neg_of_add_eq_zero_left (compatibility _ _ (upperSym z.site.1) s.1 k)
  rw [Finset.sum_add_distrib,add_comm] at e
  have u (i) : z.A i k = upper z.site.1 k i := upperSym _ i k
  simp only [f,logD,Γ,traceΓ (upperSym _) s.1]
  conv_lhs => rhs; simp only [u]
  exact e

theorem accelerationTrace :
    (∑ i, z.dUp i) + (∑ i, z.accelUp i * z.logD i) +
      (∑ i, z.accel i * z.accelUp i) = z.lapN := by
  have v :
      (∑ i, ∑ k, z.accel k * Jet.inverseD (upper z.site.1) z.site.2.1.1 i i k) +
      (∑ i, z.accelUp i * z.logD i) =
      -(∑ i, ∑ j, z.A i j * (∑ k, Γ z.site k i j * z.accel k)) := by
    simp only [accelUp,Finset.sum_mul,Finset.mul_sum]
    conv_lhs => lhs; rw [Finset.sum_comm]
    conv_lhs => rhs; rw [Finset.sum_comm]
    conv_rhs => arg 1; rw [← shuffleThree]
    rw [← Finset.sum_add_distrib,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    calc
      _ = z.accel k * ((∑ i, Jet.inverseD (upper z.site.1) z.site.2.1.1 i i k) +
            ∑ i, z.logD i * z.A i k) := by
        rw [mul_add,Finset.mul_sum,Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
        rw [z.inverseDiv s,mul_neg]
        simp only [Finset.mul_sum]
        exact congrArg Neg.neg (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  have e : (∑ i, ∑ k, z.A i k * z.da i k) = ∑ i, ∑ k, z.A i k * z.da k i := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by
      rw [show z.A k i = z.A i k from upperSym _ k i]
  simp only [dUp,Finset.sum_add_distrib,e]
  rw [add_assoc _ _ (∑ i, z.accelUp i * z.logD i),v]
  have r (i j) : upper z.site.1 i j = z.A i j := rfl
  simp only [lapN,tr,r,accelerationD,accelUp,mul_add,mul_sub,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,Finset.mul_sum]
  have t : (∑ i, ∑ j, z.accel i * (z.A i j * z.accel j)) =
      ∑ i, ∑ j, z.A i j * (z.accel j * z.accel i) :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [t]
  ring

end Observer
end Gravity.ClockRecursion.Space
