module
public import Gravity.ClockEulerHessian

/-! Metric, volume and densitized inverse variations with respect
to the configuration variables, whose first six entries store q/2. -/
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

variable {u : X}

theorem metricLine (u w : X) :
    HasDerivAt (fun t : ℝ => metric (u + t • w)) (metric w) 0 := by
  have r : (fun t : ℝ => metric (u + t • w)) = fun t : ℝ => metric u + t • metric w := by
    ext t i j
    simp only [metric,tensor,Matrix.of_apply,Pi.add_apply,Pi.smul_apply,Matrix.add_apply,
      Matrix.smul_apply,smul_eq_mul]
    ring
  rw [r]
  simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const (metric w)).const_add (metric u)

theorem volumeLine (e : (metric u).PosDef) (w : X) :
    HasDerivAt (fun t : ℝ => volumeAt (u+t • w))
      (volumeAt u * (shape u w).trace) 0 := by
  have d : DifferentiableAt ℝ root (metric u) :=
    ((ClockLocal.det.contDiffAt.sqrt e.det_pos.ne').differentiableAt (by simp))
  have m := d.hasFDerivAt.comp_hasDerivAt_of_eq 0 (metricLine u w) (by simp)
  have eq : metric w = (2:ℝ) • curvature w := rfl
  erw [volumeDerivative e,eq,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,mul_div_cancel_left₀ _
    (by norm_num : (2:ℝ) ≠ 0)] at m
  exact m

theorem inverseLine (e : (metric u).PosDef) (w : X) :
    HasDerivAt (fun t : ℝ => (metric (u+t • w))⁻¹)
      ((-2:ℝ) • (shape u w * (metric u)⁻¹)) 0 := by
  have d := (GraphRank.smoothInv e.isUnit).differentiableAt (by simp)
  have m := d.hasFDerivAt.comp_hasDerivAt_of_eq 0 (metricLine u w) (by simp)
  have eq : metric w = (2:ℝ) • curvature w := rfl
  erw [inverseDerivative (isUnit_iff_ne_zero.mpr e.det_pos.ne')] at m
  rw [eq,Matrix.mul_smul,
    Matrix.smul_mul,← neg_smul] at m
  exact m

theorem upperLine (e : (metric u).PosDef) (w : X) (i j : I) :
    HasDerivAt (fun t : ℝ => upper (u+t • w) i j)
      (-2 * raised (upper u) (tensor w) i j) 0 := by
  have m := (GraphLog.entry i j).hasFDerivAt.comp_hasDerivAt 0 (inverseLine e w)
  rw [← doubleRaise]
  exact m

include h
theorem tauValue (d : Patch → Site) :
    tau f d x = (shape (f x).1 (d x).1).trace := by
  have e := (volumeLine h (d x).1).log (by simpa using (volPos h).ne')
  simp only [zero_smul,add_zero,mul_div_cancel_left₀ _ (volPos h).ne'] at e
  exact (line ((smoothLog h).differentiableAt (by simp)) d).unique e

theorem massValue (d : Patch → Site) (i j : I) :
    dM f d i j x = volumeAt (f x).1 *
      ((shape (f x).1 (d x).1).trace * upper (f x).1 i j -
        2 * raised (upper (f x).1) (tensor (d x).1) i j) := by
  have e := (volumeLine h (d x).1).fun_mul (upperLine h (d x).1 i j)
  simp only [zero_smul,add_zero] at e
  unfold dM
  rw [(line ((smoothMass h i j).differentiableAt (by simp)) d).unique e]
  ring

theorem strainValue (d : Patch → Site) (i j : I) :
    strain f d i j x = 2 * volumeAt (f x).1 *
      (raised (upper (f x).1) (tensor (d x).1) i j -
        (shape (f x).1 (d x).1).trace * upper (f x).1 i j) := by
  rw [strain,massValue h,tauValue h,mass]
  ring

end Gravity.ClockRecursion.Space
