module
public import Gravity.ClockEulerFlux

/-! Two product rules for an arbitrary lapse. All spatial derivatives
of the variation now occur inside a total divergence. -/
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

def hess (p : Site) (N : Patch → ℝ) (x : Patch) (i j : I) :=
  partialD j (partialD i N) x - ∑ k, Γ p k i j * partialD k N x

def div (W : I → Patch → ℝ) (x : Patch) := ∑ k, partialD k (W k) x

def surface (f d : Patch → Site) (N : Patch → ℝ) (j : I) (y : Patch) :=
  N y * boundary f d j y - ∑ i, partialD i N y * strain f d i j y

theorem sumOne {F : I → Patch → ℝ}
    (s : ∀ i, DifferentiableAt ℝ (F i) x) (k : I) :
    partialD k (fun y => ∑ i, F i y) x = ∑ i, partialD k (F i) x :=
  (along (F := fun y => ∑ i, F i y) (by fun_prop) k).unique
    (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => along (s i) k)

include a b h n
theorem surfaceD (j : I) :
    partialD j (surface f d N j) x =
      N x * partialD j (boundary f d j) x + partialD j N x * boundary f d j x -
      ∑ i, (partialD i N x * partialD j (strain f d i j) x +
        strain f d i j x * partialD j (partialD i N) x) := by
  have m := massDiff a h
  have g := gammaDiff a b h
  have u : DifferentiableAt ℝ (boundary f d j) x := by unfold boundary; fun_prop
  have v := (n.differentiable (by simp) x).fun_mul u
  have w (i) := ((Jet.pd n i).differentiable (by simp) x).fun_mul (strainDiff a b h i j)
  have y : DifferentiableAt ℝ (fun z => ∑ i, partialD i N z * strain f d i j z) x := by fun_prop
  have e := (along v j).fun_sub (along y j)
  rw [sumOne w,productAt (n.differentiable (by simp) x) u,mul_comm (boundary _ _ _ _)] at e
  simp only [productAt ((Jet.pd n _).differentiable (by simp) x) (strainDiff a b h _ _)] at e
  exact (along (v.fun_sub y) j).unique e

theorem withLapse :
    N x * (∑ i, ∑ j, mass (f x) i j * rate f d x i j) =
      (∑ i, ∑ j, strain f d i j x * hess (f x) N x i j) + div (surface f d N) x := by
  have t : (∑ i, ∑ j, ∑ k, strain f d i j x * (Γ (f x) k i j * partialD k N x)) =
      ∑ k, partialD k N x * (∑ i, ∑ j, strain f d i j x * Γ (f x) k i j) := by
    simp only [Finset.mul_sum]
    conv_rhs => rw [shuffleThree]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  rw [palatini a b h,div]
  simp only [surfaceD a b h n,hess,mul_sub,Finset.mul_sum,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,t]
  simp only [flux a b h,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  conv_rhs => rhs; rhs; lhs; rw [Finset.sum_comm]
  conv_rhs => rhs; rhs; rhs; rw [Finset.sum_comm]
  ring

end Gravity.ClockRecursion.Space
