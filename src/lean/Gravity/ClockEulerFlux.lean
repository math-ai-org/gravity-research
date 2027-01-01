module
public import Gravity.ClockEulerTrace

/-! Rewrite the Palatini vector as the covariant divergence of the
trace-reversed perturbation. The two trace terms come from different
parts of the variation. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion.Space
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff Matrix Matrix.Norms.Operator
open Potential
open Jet (smooth Triple Quad)
open Gravity.ClockRecursion.Potential.Normal (Γ ricci compatible gammaSym)
variable {f d : Patch → Site} {x : Patch} {p : Site}
variable (a : Honest f) (b : Honest d) (h : (metric (f x).1).PosDef)

def strain (f d : Patch → Site) (i j : I) (y : Patch) :=
  -(dM f d i j y + tau f d y * mass (f y) i j)

include a b h
theorem tauDiff : DifferentiableAt ℝ (tau f d) x :=
  ((((smoothLog h).fderiv_right (m := ∞) (by simp)).comp x a.reg.contDiffAt).clm_apply
    b.reg.contDiffAt).differentiableAt (by simp)

theorem dMDiff (i j : I) : DifferentiableAt ℝ (dM f d i j) x :=
  ((((smoothMass h i j).fderiv_right (m := ∞) (by simp)).comp x a.reg.contDiffAt).clm_apply
    b.reg.contDiffAt).differentiableAt (by simp)

theorem strainDiff (i j : I) : DifferentiableAt ℝ (strain f d i j) x :=
  ((dMDiff a b h i j).fun_add ((tauDiff a b h).fun_mul (massDiff a h i j))).neg

theorem strainD (i j : I) :
    partialD j (strain f d i j) x = -(partialD j (dM f d i j) x +
      (tau f d x * partialD j (fun y => mass (f y) i j) x +
        mass (f x) i j * partialD j (tau f d) x)) := by
  rw [← productAt (tauDiff a b h) (massDiff a h i j)]
  exact (along (strainDiff a b h i j) j).unique
    ((along (dMDiff a b h i j) j).fun_add
      (along ((tauDiff a b h).fun_mul (massDiff a h i j)) j)).neg

theorem flux (i : I) :
    boundary f d i x = (∑ j, partialD j (strain f d i j) x) +
      ∑ j, ∑ k, strain f d j k x * Γ (f x) i j k := by
  have t : (∑ j, ∑ k, mass (f x) j i * dΓ f d k j k x) =
      ∑ j, mass (f x) i j * partialD j (tau f d) x := by
    exact Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum,traceLine a b h,massSym _ j i];rfl
  rw [boundary,t]
  simp only [strainD a b h,strain,neg_mul,add_mul,mul_assoc,Finset.sum_neg_distrib,
    Finset.sum_add_distrib,← Finset.mul_sum]
  change (∑ j, ∑ k, mass (f x) j k * change f d x i j k) - _ = _
  linear_combination contractedLine a b h i + tau f d x * contractedMass a h i

end Gravity.ClockRecursion.Space
