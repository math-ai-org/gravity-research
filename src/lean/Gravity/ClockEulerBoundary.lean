module
public import Gravity.ClockEulerContraction

/-! Spatial Palatini identity. The divergence is explicit because
it must be integrated against a nonconstant lapse. -/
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

def boundary (f d : Patch → Site) (k : I) (y : Patch) :=
  (∑ i, ∑ j, mass (f y) i j * dΓ f d k i j y) -
    ∑ i, ∑ j, mass (f y) i k * dΓ f d j i j y

theorem along {F : Patch → ℝ} (s : DifferentiableAt ℝ F x) (i : I) :
    HasDerivAt (fun t : ℝ => F (x+t • dir i)) (partialD i F x) 0 :=
  line (f := id) (x := x) (F := F) s (fun _ => dir i)

theorem sumTwo {F : I → I → Patch → ℝ}
    (s : ∀ i j, DifferentiableAt ℝ (F i j) x) (k : I) :
    partialD k (fun y => ∑ i, ∑ j, F i j y) x = ∑ i, ∑ j, partialD k (F i j) x := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun j _ => along (s i j) k
  exact (along (F := fun y => ∑ i, ∑ j, F i j y) (by fun_prop) k).unique h

include a b h
theorem gammaDiff (c i j : I) : DifferentiableAt ℝ (dΓ f d c i j) x :=
  ((((smoothΓ h c i j).fderiv_right (m := ∞) (by simp)).comp x a.reg.contDiffAt).clm_apply
    b.reg.contDiffAt).differentiableAt (by simp)

theorem partD (k : I) :
    partialD k (boundary f d k) x =
      (∑ i, ∑ j, (mass (f x) i j * partialD k (dΓ f d k i j) x +
        change f d x k i j * drift (mass (f x)) (Γ (f x)) k i j)) -
      ∑ i, ∑ j, (mass (f x) i k * partialD k (dΓ f d j i j) x +
        change f d x j i j * drift (mass (f x)) (Γ (f x)) k i k) := by
  have m := massDiff a h
  have g := gammaDiff a b h
  have l (i j) := (m i j).fun_mul (g k i j)
  have r (i j) := (m i k).fun_mul (g j i j)
  have u := (along (F := fun y => ∑ i, ∑ j, mass (f y) i j * dΓ f d k i j y)
    (x := x) (by fun_prop) k).fun_sub (along
      (F := fun y => ∑ i, ∑ j, mass (f y) i k * dΓ f d j i j y) (x := x) (by fun_prop) k)
  rw [sumTwo l,sumTwo r] at u
  simp only [productAt (m _ _) (g _ _ _),massD a h] at u
  exact (along (F := boundary f d k) (x := x) (by unfold boundary;fun_prop) k).unique u

omit a b h in
theorem shuffleThree (P : I → I → I → ℝ) :
    (∑ k, ∑ i, ∑ j, P k i j) = ∑ i, ∑ j, ∑ k, P k i j := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem palatini :
    (∑ i, ∑ j, mass (f x) i j * rate f d x i j) =
      ∑ k, partialD k (boundary f d k) x := by
  have s := link (C := Γ (f x)) (L := change f d x)
    (fun k => gammaSym (a.compatible x) k) (fun k => torsion a b h k) (mass (f x))
  simp only [partD a b h,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    mul_comm (change f d x _ _ _)]
  conv_rhs =>
    lhs
    lhs
    rw [shuffleThree]
  conv_rhs => lhs; rhs; rw [shuffleThree]
  conv_rhs => rhs; lhs; rw [Finset.sum_comm]
  conv_rhs => rhs; rhs; rw [Finset.sum_comm]
  simp only [Finset.sum_sub_distrib,mul_add,Finset.sum_add_distrib] at s
  simp only [rate,mul_add,mul_sub,Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  linear_combination -s

end Gravity.ClockRecursion.Space
