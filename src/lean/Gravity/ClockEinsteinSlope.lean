module
public import Gravity.ClockEinsteinCodazzi

/-! Differentiate the momentum density along the measured slice,
using the Legendre relation on a neighborhood of the point. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion.Space
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff Matrix Matrix.Norms.Operator
open Potential
open Jet (smooth Triple Quad)
open Gravity.ClockRecursion.Potential.Normal (Γ ricci compatible gammaSym)
variable {f d : Patch → Site} {x : Patch} {p : Site}

variable {P : Patch → X} (a : Honest f) (h : (metric (f x).1).PosDef) (v : ContDiff ℝ ∞ P)

namespace Observer
variable {z : Observer} {B : ℝ} {S : Patch → Mat}

structure Related (z : Observer) (B : ℝ) (f : Patch → Site)
    (P : Patch → X) (S : Patch → Mat) (x : Patch) : Prop where
  base : z.site = f x
  shape : S x = z.W
  deriv : ∀ i, HasDerivAt (fun t : ℝ => S (x+t • dir i)) (z.slope i) 0
  momentum : ∀ᶠ y in 𝓝 x, density (P y) * metric (f y).1 =
    (volumeAt (f y).1 * B) • rev (S y)

theorem reverseLine {F : ℝ → Mat} {D : Mat} (r : HasDerivAt F D 0) :
    HasDerivAt (fun t => rev (F t)) (rev D) 0 :=
  r.fun_sub ((traceLineAt r).smul_const (1:Mat))

variable (c : Related z B f P S x)
include c
theorem Related.read (i j : I) : covector f P i j x = volumeAt (f x).1 * B * rev z.W i j := by
  rw [covector,c.momentum.self_of_nhds,c.shape,Matrix.smul_apply,smul_eq_mul]

include a v h
theorem Related.along (i j : I) :
    partialD i (covector f P i j) x =
      volumeAt (f x).1 * B * (z.logD i * rev z.W i j + rev (z.slope i) i j) := by
  have r := a.atSite h
  have u := ((Space.along r.radiusDiff i).mul_const B).smul (reverseLine (c.deriv i))
  have l : z.logD i = tr (upper (f x).1) ((f x).2.1.1 i) := by
    rw [logD,c.base]
    exact traceΓ (upperSym _) (a.compatible x).1 i
  have e := (GraphLog.entry i j).hasFDerivAt.comp_hasDerivAt 0 u
  have b : DifferentiableAt ℝ (covector f P i j) x := by
    unfold covector
    simp only [Matrix.mul_apply]
    exact DifferentiableAt.fun_sum fun k _ =>
      (((contDiff_pi.mp v (slot i k)).div_const _).differentiable (by simp) x).fun_mul
        (((contDiff_pi.mp a.reg.fst (slot k j)).differentiable (by simp) x).const_mul 2)
  apply (Space.along b i).unique
  have d := c.momentum
  have t : Tendsto (fun t : ℝ => x+t • dir i) (𝓝 0) (𝓝 x) := by
    have k : Continuous (fun t : ℝ => x+t • dir i) := by fun_prop
    simpa using k.tendsto 0
  have g : (fun t : ℝ => covector f P i j (x+t • dir i)) =ᶠ[𝓝 0]
      (GraphLog.entry i j ∘ ((fun t : ℝ => volumeAt (f (x+t • dir i)).1 * B) •
        fun t : ℝ => rev (S (x+t • dir i)))) := by
    filter_upwards [t.eventually d] with t ht
    rw [covector,ht]
    rfl
  have m := e.congr_of_eventuallyEq g
  convert m using 1
  simp only [zero_smul,add_zero,c.shape,r.radiusD,← l]
  change _ = ((volumeAt (f x).1 * B) • rev (z.slope i) +
    (volumeAt (f x).1 * z.logD i * B) • rev z.W) i j
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  ring

end Observer
end Gravity.ClockRecursion.Space
