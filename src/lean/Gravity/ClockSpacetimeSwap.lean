module
public import Gravity.ClockSpacetimeLog

/-! Difference between the two mixed Ricci contractions before
inserting any derivatives of the connection. -/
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

def order (i j : I) := z.component (some i) none (some j) (some i) 0 0

def product (i j : I) :=
  ∑ k, (z.W k j * Γ z.site i i k - z.W k i * Γ z.site i j k)

include s p
theorem expansion (i j : I) :
    z.order i j = z.accel j * z.W i i - z.K i j * z.accelUp i +
      z.accel i * (z.W i j + z.shift i j) +
      ∑ k, ((z.W k j + z.shift k j) * Γ z.site i i k -
        Γ z.site k i j * (z.W i k + z.shift i k) + z.shift k i * Γ z.site i k j) := by
  simp only [order,component,Fintype.sum_option,z.intrinsic s,z.shiftTerm p,z.extrinsic,z.acceleration,
    z.shapeTerm,z.lapse,comm,accelUp,neg_mul,sub_neg_eq_add,sub_zero,zero_add]

theorem correction (j : I) :
    (∑ i, z.order i j) = z.accel j * z.W.trace +
      (∑ i, z.accel i * z.shift i j) + (∑ k, z.shift k j * z.logD k) +
      ∑ i, z.product i j := by
  have h : (∑ i, z.K i j * z.accelUp i) = ∑ i, z.accel i * z.W i j := by
    simp only [accelUp,W,Matrix.mul_apply,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    have e : z.A k i = z.A i k := upperSym _ k i
    rw [e];ring
  have v : (∑ i, ∑ k, z.shift k j * Γ z.site i i k) = ∑ k, z.shift k j * z.logD k := by
    rw [Finset.sum_comm]
    simp only [logD,Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by
      rw [Potential.Normal.gammaSym s i i k]
  have e (M : Mat) :
      (∑ i, ∑ k, Γ z.site k i j * M i k) = ∑ i, ∑ k, M k i * Γ z.site i j k := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by
      rw [Potential.Normal.gammaSym s i k j,mul_comm]
  simp only [z.expansion s p,product,add_mul,mul_add,Matrix.trace,Matrix.diag_apply,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,h,v,e]
  simp only [Finset.mul_sum,logD,Potential.Normal.gammaSym s _ _ j]
  ring

end Observer
end Gravity.ClockRecursion.Space
