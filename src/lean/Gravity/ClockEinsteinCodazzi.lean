module
public import Gravity.ClockEinsteinMomentum

/-! Codazzi contraction with a mixed, weight-one, trace-reversed
momentum. The derivative of the trace cancels by the product rule. -/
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

def rev (M : Mat) := M - M.trace • (1 : Mat)
def logD (i : I) := ∑ k, Γ z.site k i k

include s
theorem codazzi (j : I) :
    z.vectorRicci j = ∑ i,
      (z.logD i * rev z.W i j + rev (z.slope i) i j -
        ∑ k, Γ z.site k i j * rev z.W i k) := by
  have v : (∑ i, ∑ k, z.W k j * Γ z.site i i k) =
      ∑ i, z.logD i * z.W i j := by
    rw [Finset.sum_comm]
    simp only [logD,Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by
      rw [gammaSym s i i k,mul_comm]
  have u : (∑ i, ∑ k, z.W k i * Γ z.site i j k) =
      ∑ i, ∑ k, Γ z.site k i j * z.W i k := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by
      rw [gammaSym s k j i,mul_comm]
  simp only [vectorRicci,z.mixedR s,Finset.sum_add_distrib,Finset.sum_sub_distrib,u,v,
    rev,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,mul_ite,mul_one,
    mul_zero,mul_sub,Finset.sum_ite_eq',Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  simp only [logD,Matrix.trace,Matrix.diag_apply,gammaSym s _ _ j,Finset.sum_mul]
  ring

end Observer
end Gravity.ClockRecursion.Space
