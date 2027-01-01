module
public import Gravity.ClockEulerMetric

/-! First variation of N√q R, including both lapse Hessian terms
and the exact divergence for a compact variation. -/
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

def weighted (p : Site) := volumeAt p.1 * tr (upper p.1) (ricci p)

def response (u w : X) (Q : Matrix3) :=
  (shape u w).trace * tr (upper u) Q -
    2 * tr (raised (upper u) (tensor w)) Q

def shear (u w : X) (Q : Matrix3) :=
  2 * (tr (raised (upper u) (tensor w)) Q - (shape u w).trace * tr (upper u) Q)

def force (p : Site) (N : Patch → ℝ) (x : Patch) (w : X) :=
  volumeAt p.1 * (N x * response p.1 w (ricci p) + shear p.1 w (hess p N x))

include h
theorem responseEq (d : Patch → Site) (Q : Matrix3) :
    (∑ i, ∑ j, dM f d i j x * Q i j) =
      volumeAt (f x).1 * response (f x).1 (d x).1 Q := by
  simp only [massValue h,response,tr,sub_mul,mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum,
    mul_sub]

theorem shearEq (d : Patch → Site) (Q : Matrix3) :
    (∑ i, ∑ j, strain f d i j x * Q i j) =
      volumeAt (f x).1 * shear (f x).1 (d x).1 Q := by
  simp only [strainValue h,shear,tr,sub_mul,mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum]
  ring

include a b
theorem weightedLine :
    HasDerivAt (fun t : ℝ => weighted (f x + t • d x))
      (volumeAt (f x).1 * response (f x).1 (d x).1 (ricci (f x)) +
        ∑ i, ∑ j, mass (f x) i j * rate f d x i j) 0 := by
  have u := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      (line ((smoothMass h i j).differentiableAt (by simp)) d).fun_mul (ricciLine a b h i j)
  have v (p : Site) : weighted p = ∑ i, ∑ j, mass p i j * ricci p i j := by
    simp only [weighted,tr,Finset.mul_sum,mass,mul_assoc]
  simp only [zero_smul,add_zero,Finset.sum_add_distrib] at u
  simp only [v,← responseEq h d (ricci (f x))]
  exact u

include n
theorem curvatureLine :
    HasDerivAt (fun t : ℝ => N x * weighted (f x + t • d x))
      (force (f x) N x (d x).1 + div (surface f d N) x) 0 := by
  have u := (weightedLine a b h).const_mul (N x)
  rw [mul_add,withLapse a b h n,shearEq h] at u
  convert u using 1
  unfold force
  ring

end Gravity.ClockRecursion.Space
