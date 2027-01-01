module
public import Gravity.ClockSpacetimeAcceleration

/-! Direct normal Ricci contraction without using skew symmetry
of spacetime curvature. -/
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

def normalTerm (i : I) :=
  z.component (some i) none none (some i) (z.dUp i) (z.rateW i i)

include p s
theorem expandNormal (i : I) :
    z.normalTerm i = z.dUp i - z.rateW i i + z.accel i * z.accelUp i +
      ∑ k, (z.accelUp k * Γ z.site i i k - z.W k i * z.W i k -
        z.W k i * z.shift i k + z.shift k i * z.W i k) := by
  simp only [normalTerm,component,Fintype.sum_option,z.zero,z.unit,z.intrinsic s,z.shapeTerm,
    z.shiftTerm p,z.acceleration,comm,accelUp,zero_mul,sub_zero,
    neg_mul,sub_neg_eq_add,zero_add,← add_assoc]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem directNormal : ∑ i, z.normalTerm i = z.timeRicci := by
  have t : (∑ i, ∑ k, z.accelUp k * Γ z.site i i k) = ∑ i, z.accelUp i * z.logD i := by
    rw [Finset.sum_comm]
    simp only [logD,Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by rw [gammaSym s i i k]
  have e : (∑ i, ∑ k, z.W k i * z.shift i k) = ∑ i, ∑ k, z.shift k i * z.W i k := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have y : (∑ i, ∑ k, z.W k i * z.W i k) = (z.W*z.W).trace := by
    rw [Finset.sum_comm]
    rfl
  have q : z.rateW.trace = z.transported.trace := by
    rw [z.rateEq p,Matrix.trace_sub,Matrix.trace_add,Matrix.trace_mul_comm z.W,add_sub_cancel_right]
  have c : z.timeRicci = -(z.transported.trace + (z.W*z.W).trace - z.lapN) := by
    rw [timeRicci,z.contract,z.tidalEq s p,lapN,z.contract]
    simp only [transported,mul_sub,Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul,
      ← Matrix.mul_assoc,W]
    ring
  simp only [z.expandNormal s p,Finset.sum_add_distrib,Finset.sum_sub_distrib,t,e,y,c]
  rw [show (∑ i, z.rateW i i) = z.transported.trace from q]
  linear_combination z.accelerationTrace s

end Observer
end Gravity.ClockRecursion.Space
