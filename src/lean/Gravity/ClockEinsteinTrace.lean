module
public import Gravity.ClockEinsteinRate

/-! Spatial Ricci tensor and scalar in the transported mixed basis.
The contraction formulas retain all terms in the lapse Hessian. -/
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

def spatialScalar := tr (upper z.site.1) (ricci z.site)
def lapN := tr (upper z.site.1) z.accelerationD

theorem raisedTrace (w : X) (R : Matrix3) :
    tr (raised (upper z.site.1) (Potential.tensor w)) R =
      (z.A * Matrix.of R * shape z.site.1 w).trace := by
  rw [Matrix.trace_mul_cycle]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.of_apply,tr]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  symm
  change ((shape z.site.1 w * (metric z.site.1)⁻¹) i j) * R j i =
    raised (upper z.site.1) (Potential.tensor w) j i * R j i
  rw [doubleRaise,raisedSym _ _ (symmetric _) i j]

theorem stressTrace (L : Mat) :
    (z.tensor * L).trace =
      (z.transported * L).trace + z.W.trace * (z.W * L).trace -
      (z.transported.trace + z.W.trace^2) * L.trace - 2 * (rev z.W * z.W * L).trace := by
  simp only [tensor,rev,add_mul,sub_mul,Matrix.smul_mul,Matrix.trace_sub,Matrix.trace_add,
    Matrix.trace_smul,one_mul,smul_eq_mul]
  ring

include s p
theorem ricciMixed :
    z.A * Matrix.of z.spaceRicci =
      z.A * Matrix.of (ricci z.site) + z.transported + z.W.trace • z.W -
        z.A * Matrix.of z.accelerationD := by
  rw [z.spatialProjection s p,transported]
  simp only [mul_add,mul_sub,Matrix.mul_smul,← Matrix.mul_assoc,W]
  abel

theorem curvatureScalar :
    z.scalarR = z.spatialScalar + 2 * z.transported.trace +
      z.W.trace^2 + (z.W * z.W).trace - 2*z.lapN := by
  rw [scalarR,z.contract,z.ricciMixed s p,timeRicci,z.contract,z.tidalEq s p,spatialScalar,
    lapN,z.contract,z.contract]
  simp only [transported,mul_sub,Matrix.trace_sub,Matrix.trace_add,Matrix.trace_smul,
    smul_eq_mul,← Matrix.mul_assoc,W]
  ring

end Observer
end Gravity.ClockRecursion.Space
