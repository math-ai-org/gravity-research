module
public import Gravity.ClockEulerMatter

/-! Spatial divergence of the scalar current. -/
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
variable {N : Patch → ℝ} (n : smooth N)

open Gravity.ClockRecursion.Potential.Normal (Hess)
def current (f : Patch → Site) (j : I) (y : Patch) :=
  ∑ i, mass (f y) i j * (f y).2.1.2 i

def laplace (p : Site) := tr (upper p.1) (Hess p)

def tilt (p : Site) (N : Patch → ℝ) (x : Patch) :=
  ∑ i, ∑ j, upper p.1 i j * p.2.1.2 i * partialD j N x

include a
theorem Honest.ds (j i : I) (x : Patch) :
    partialD j (fun y => (f y).2.1.2 i) x = (f x).2.2.2 j i := by
  have e := congrArg (fun p : Site => p.2.2.2 j i) (a.data x)
  have v : smooth (field 6 (fun y => (f y).1)) := contDiff_pi.mp a.reg.fst _
  have u : (fun y => (f y).2.1.2 i) = D i (field 6 (fun y => (f y).1)) := by
    rw [D_eq _ v]
    exact funext fun y => (a.s y i).symm
  rw [u,← D_eq j (regularD _ v)]
  exact e

theorem slopeDiff (i : I) : DifferentiableAt ℝ (fun y => (f y).2.1.2 i) x :=
  (contDiff_pi.mp a.reg.snd.fst.snd i).differentiable (by simp) x

include h
theorem currentDiff (j : I) : DifferentiableAt ℝ (current f j) x := by
  exact DifferentiableAt.fun_sum fun i _ => (massDiff a h i j).fun_mul (slopeDiff a i)

theorem currentD (j : I) :
    partialD j (current f j) x = ∑ i, (mass (f x) i j * (f x).2.2.2 j i +
      (f x).2.1.2 i * partialD j (fun y => mass (f y) i j) x) := by
  have g (i) := (massDiff a h i j).fun_mul (slopeDiff a i)
  unfold current
  rw [sumOne g]
  simp only [productAt (massDiff a h _ _) (slopeDiff a _),Honest.ds a]

theorem laplaceEq : div (current f) x = volumeAt (f x).1 * laplace (f x) := by
  rw [div]
  simp only [currentD a h,Finset.sum_add_distrib]
  have t (i : I) : ∑ j, (f x).2.1.2 i * partialD j (fun y => mass (f y) i j) x =
      -(∑ j, ∑ k, mass (f x) j k * (Γ (f x) i j k * (f x).2.1.2 i)) := by
    rw [← Finset.mul_sum,eq_neg_of_add_eq_zero_left (contractedMass a h i)]
    simp only [mul_neg,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  conv_lhs => lhs;rw [Finset.sum_comm]
  conv_lhs => rhs;rw [Finset.sum_comm]
  simp only [t,Finset.sum_neg_distrib]
  conv_lhs => rhs;arg 1;rw [shuffleThree]
  simp only [laplace,tr,Hess,Finset.mul_sum,mul_sub,Finset.sum_sub_distrib,mass,mul_assoc]
  rfl

end Gravity.ClockRecursion.Space
