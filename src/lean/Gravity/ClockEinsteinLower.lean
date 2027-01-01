module
public import Gravity.ClockEinsteinNormal

/-! Lower the free index of the momentum divergence before inserting
the Legendre transform. Derivatives of the metric cannot be dropped. -/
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

def covector (f : Patch → Site) (P : Patch → X) (i j : I) (y : Patch) :=
  (density (P y) * metric (f y).1) i j

def momentumDiv (f : Patch → Site) (P : Patch → X) (x : Patch) (j : I) :=
  ∑ i, (partialD i (covector f P i j) x -
    ∑ k, Γ (f x) k i j * covector f P i k x)

theorem qGamma (e : (metric p.1).PosDef) (j i k : I) :
    ∑ l, metric p.1 j l * Γ p l i k = Jet.lower p.2.1.1 j i k := by
  let u := fun b => Jet.lower p.2.1.1 b i k
  have r : metric p.1 *ᵥ ((metric p.1)⁻¹ *ᵥ u) = u := by
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr e.det_pos.ne'),
      Matrix.one_mulVec]
  exact congrFun r j

theorem densitySwap (X : ClockKinetic.X) (i j : I) : density X i j = density X j i :=
  congrArg (fun M : Mat => M j i) (densitySym X)

theorem metricSwap (u : X) (i j : I) : metric u i j = metric u j i :=
  congrArg (fun M : Mat => M j i) (metricSym u)

include a v
theorem lowerD (x : Patch) (i j : I) :
    partialD i (covector f P i j) x =
      ∑ k, (density (P x) i k * (2 * (f x).2.1.1 i k j) +
        metric (f x).1 j k * partialD i (fun y => density (P y) k i) x) := by
  have d (k) : DifferentiableAt ℝ (fun y => density (P y) i k) x :=
    ((contDiff_pi.mp v (slot i k)).div_const _).differentiable (by simp) x
  have g (k) := ((contDiff_pi.mp a.reg.fst (slot k j)).differentiable (by simp) x).hasFDerivAt
  have m (k) : DifferentiableAt ℝ (fun y => metric (f y).1 k j) x :=
    ((g k).const_mul 2).differentiableAt
  have e (k) : partialD i (fun y => metric (f y).1 k j) x = 2 * (f x).2.1.1 i k j := by
    rw [← a.g]
    exact congrArg (fun T : Patch →L[ℝ] ℝ => T (dir i)) ((g k).const_mul 2).fderiv
  unfold covector
  simp only [Matrix.mul_apply]
  rw [sumOne (fun k => (d k).fun_mul (m k))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [productAt (d k) (m k),e,metricSwap _ k j]
  simp only [densitySwap _ i k]

include h
theorem corrected (i j : I) :
    partialD i (covector f P i j) x - (∑ k, Γ (f x) k i j * covector f P i k x) =
    ∑ k, (metric (f x).1 j k * partialD i (fun y => density (P y) k i) x +
      Jet.lower (f x).2.1.1 j i k * density (P x) i k) := by
  rw [lowerD a v]
  simp only [covector,Matrix.mul_apply,Finset.mul_sum]
  conv_lhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : (∑ l, Γ (f x) l i j * (density (P x) i k * metric (f x).1 k l)) =
      density (P x) i k * Jet.lower (f x).2.1.1 k i j := by
    rw [← qGamma h,Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [e,Jet.lower,Jet.lower,(a.compatible x).1 i j k,
    (a.compatible x).1 k j i,(a.compatible x).1 j k i]
  ring

end Gravity.ClockRecursion.Space
