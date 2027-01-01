module
public import Gravity.ClockEinsteinDensity

/-! Differentiate the metric inverse, volume and shape along a
normal curve. Only the values and first derivatives at the event
enter the identities. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion.Space
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff Matrix Matrix.Norms.Operator
open Potential
open Jet (smooth Triple Quad)
open Gravity.ClockRecursion.Potential.Normal (Γ ricci compatible gammaSym)

namespace Observer
variable (z : Observer) (s : compatible z.site) (p : z.q.PosDef)

variable {Q : ℝ → Mat} {v : ℝ → X} (q0 : Q 0 = z.q) (v0 : v 0 = z.velocity)
    (dq : HasDerivAt Q z.normalQ 0) (dv : HasDerivAt v z.bend 0)

def form : X →L[ℝ] Mat :=
  LinearMap.toContinuousLinearMap {
    toFun := curvature
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

def scalarMap : X →L[ℝ] ℝ := ContinuousLinearMap.proj 6

include p q0 dq
theorem pathVolume :
    HasDerivAt (fun t => root (Q t))
      (volumeAt z.site.1 * (z.W.trace + z.shift.trace)) 0 := by
  have d : DifferentiableAt ℝ root z.q :=
    ((ClockLocal.det.contDiffAt.sqrt p.det_pos.ne').differentiableAt (by simp))
  have m := d.hasFDerivAt.comp_hasDerivAt_of_eq 0 dq q0.symm
  erw [volumeDerivative p] at m
  rw [← z.traceQ p]
  exact m

theorem pathInverse :
    HasDerivAt (fun t => (Q t)⁻¹) (-(z.A * z.normalQ * z.A)) 0 := by
  have d := (GraphRank.smoothInv p.isUnit).differentiableAt (by simp)
  have m := d.hasFDerivAt.comp_hasDerivAt_of_eq 0 dq q0.symm
  erw [inverseDerivative (isUnit_iff_ne_zero.mpr p.det_pos.ne')] at m
  exact m

include v0 dv
theorem pathW :
    HasDerivAt (fun t => (Q t)⁻¹ * curvature (v t)) z.rateW 0 := by
  have d : HasDerivAt (fun t => curvature (v t)) (curvature z.bend) 0 :=
    form.hasFDerivAt.comp_hasDerivAt 0 dv
  have m := (z.pathInverse p q0 dq).fun_mul d
  rw [q0,v0,neg_mul,Matrix.mul_assoc (z.A * z.normalQ),add_comm,← sub_eq_add_neg] at m
  exact m

theorem pathScalar :
    HasDerivAt (fun t => root (Q t) * v t 6)
      (volumeAt z.site.1 * (z.W.trace + z.shift.trace) * z.velocity 6 +
        volumeAt z.site.1 * z.bend 6) 0 := by
  have d : HasDerivAt (fun t => v t 6) (z.bend 6) 0 :=
    scalarMap.hasFDerivAt.comp_hasDerivAt 0 dv
  have m := (z.pathVolume p q0 dq).fun_mul d
  rw [q0,v0] at m
  exact m

theorem pathTensor (B : ℝ) :
    HasDerivAt (fun t => (root (Q t)*B) • rev ((Q t)⁻¹ * curvature (v t)))
      (((z.W.trace + z.shift.trace) * (volumeAt z.site.1*B)) • rev z.W +
        (volumeAt z.site.1*B) • rev z.rateW) 0 := by
  have m := ((z.pathVolume p q0 dq).mul_const B).smul (reverseLine (z.pathW p q0 v0 dq dv))
  rw [q0,v0,add_comm,mul_right_comm (volumeAt z.site.1),mul_comm _ (z.W.trace + _)] at m
  exact m

end Observer
end Gravity.ClockRecursion.Space
