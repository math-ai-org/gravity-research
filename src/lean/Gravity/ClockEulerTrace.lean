module
public import Gravity.ClockEulerBoundary

/-! The trace of the connection is a derivative of log volume. The
identity is differentiated on the open cone of positive metrics. -/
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

def logVol (p : Site) := Real.log (volumeAt p.1)
def tau (f d : Patch → Site) := delta logVol f d
def dM (f d : Patch → Site) (i j : I) := delta (fun p => mass p i j) f d

theorem volPos (h : (metric p.1).PosDef) : 0 < volumeAt p.1 := Real.sqrt_pos.mpr h.det_pos

theorem smoothLog (h : (metric p.1).PosDef) : ContDiffAt ℝ ∞ logVol p :=
  ((smoothVolume h).comp (f := Prod.fst) p contDiffAt_fst).log (volPos h).ne'

theorem smoothMass (h : (metric p.1).PosDef) (i j : I) :
    ContDiffAt ℝ ∞ (fun z : Site => mass z i j) p :=
  ((smoothVolume h).comp (f := Prod.fst) p contDiffAt_fst).mul
    (((contDiffAt_pi.mp (contDiffAt_pi.mp (smoothUpper h) i) j)).comp
      (f := Prod.fst) p contDiffAt_fst)

include a h
theorem trace (i : I) :
    partialD i (fun y => logVol (f y)) x = ∑ k, Γ (f x) k i k := by
  have e := a.atSite h
  have m := (along e.radiusDiff i).log (by simpa using (volPos h).ne')
  simp only [zero_smul,add_zero,e.radiusD,mul_div_cancel_left₀ _ (volPos h).ne'] at m
  rw [show (∑ k, Γ (f x) k i k) = _ from traceΓ (upperSym _) (a.compatible x).1 i]
  exact (along (F := fun y => logVol (f y))
    (((smoothLog h).differentiableAt (by simp)).comp x (a.reg.differentiable (by simp) x)) i).unique m

theorem contractedMass (i : I) :
    (∑ j, partialD j (fun y => mass (f y) i j) x) +
    (∑ j, ∑ k, mass (f x) j k * Γ (f x) i j k) = 0 := by
  simp only [massD a h,contracted (C := Γ (f x)) (fun k => gammaSym (a.compatible x) k),
    neg_add_cancel]

include b
theorem traceLine (i : I) :
    partialD i (tau f d) x = ∑ k, change f d x k i k := by
  have r := commute (smoothLog h) (a.reg.differentiable (by simp) x)
    (b.reg.differentiable (by simp) x) i
  apply r.unique
  apply (HasDerivAt.fun_sum (u := Finset.univ) fun k _ => gammaLine h d k i k).congr_of_eventuallyEq
  filter_upwards [openLine h (d x)] with t ht
  exact trace (x := x) (a.linear b t) ht i

theorem contractedLine (i : I) :
    (∑ j, partialD j (dM f d i j) x) +
    (∑ j, ∑ k, dM f d j k x * Γ (f x) i j k) +
    (∑ j, ∑ k, mass (f x) j k * change f d x i j k) = 0 := by
  have u := (HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    commute (smoothMass h i j) (a.reg.differentiable (by simp) x)
      (b.reg.differentiable (by simp) x) j).fun_add
    (HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
        (line ((smoothMass h j k).differentiableAt (by simp)) d).fun_mul (gammaLine h d i j k))
  simp only [zero_smul,add_zero,Finset.sum_add_distrib,← add_assoc] at u
  apply u.unique
  apply (hasDerivAt_const (x := (0:ℝ)) (c := (0:ℝ))).congr_of_eventuallyEq
  filter_upwards [openLine h (d x)] with t ht
  exact contractedMass (x := x) (a.linear b t) ht i

end Gravity.ClockRecursion.Space
