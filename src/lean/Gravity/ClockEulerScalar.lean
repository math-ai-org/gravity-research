module
public import Gravity.ClockEulerCurrent

/-! The scalar field equation comes from the gradient term in the
same density as the metric response. -/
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

def flow (f d : Patch → Site) (N : Patch → ℝ) (j : I) (y : Patch) :=
  (N y * (d y).1 6) * current f j y

def drive (p : Site) (N : Patch → ℝ) (x : Patch) :=
  N x * laplace p + tilt p N x

theorem divMul {W : I → Patch → ℝ} (r : ∀ j, DifferentiableAt ℝ (W j) x)
    {F : Patch → ℝ} (v : DifferentiableAt ℝ F x) :
    div (fun j y => F y * W j y) x =
      F x * div W x + ∑ j, W j x * partialD j F x := by
  simp only [div,productAt v (r _),Finset.sum_add_distrib,Finset.mul_sum]

include a h
omit a h in
theorem transport (N : Patch → ℝ) :
    (∑ j, current f j x * partialD j N x) = volumeAt (f x).1 * tilt (f x) N x := by
  simp only [current,tilt,Finset.sum_mul,mass,mul_assoc,Finset.mul_sum]
  rw [Finset.sum_comm]

include b n
theorem scalarFlux :
    N x * volumeAt (f x).1 * cross (f x) (d x) =
      div (flow f d N) x - volumeAt (f x).1 * drive (f x) N x * (d x).1 6 := by
  have u := (contDiff_pi.mp b.reg.fst 6).differentiable (by simp) x
  have m := n.differentiable (by simp) x
  have e := divMul (currentDiff a h) (m.fun_mul u)
  have w := transport (f := f) (x := x) (fun y => (d y).1 6)
  simp only [Honest.s b] at w
  rw [laplaceEq a h] at e
  have v (j) : current f j x * partialD j (fun y => N y * (d y).1 6) x =
      N x * (current f j x * (d x).2.1.2 j) +
        (d x).1 6 * (current f j x * partialD j N x) := by
    rw [productAt m u,Honest.s b]
    ring
  simp only [v,Finset.sum_add_distrib,← Finset.mul_sum,w,transport] at e
  unfold flow drive
  rw [e]
  simp only [tilt,Honest.s b,cross]
  ring

theorem scalarLine (U : ℝ) (P : X) :
    HasDerivAt (fun t : ℝ => N x * scalarEnergy U (f x + t • d x) P)
      (volumeAt (f x).1 * (N x * sourceRate U (f x) P (d x).1 - drive (f x) N x * (d x).1 6)
        + div (flow f d N) x) 0 := by
  have r := (matterLine h (d x) P U).const_mul (N x)
  convert r using 1
  linear_combination -scalarFlux a b h n

end Gravity.ClockRecursion.Space
