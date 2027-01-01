module
public import Gravity.ClockEinsteinTrace

/-! The residual is defined from the four-dimensional Einstein tensor
and scalar stress. Its contraction is evaluated independently of the
Hamilton equation. -/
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

open Gravity.ClockRecursion.Potential.Normal (outer)
def residual (B U : ℝ) :=
  (2*B) • Matrix.of z.spaceRicci +
  (U - B*z.scalarR + z.gradientNorm/2) • z.q - Matrix.of (outer z.site.2.1.2)

theorem entry (B U : ℝ) (i j : I) :
    z.residual B U i j =
      2*B*z.einstein (some i) (some j) + U*z.metric4 (some i) (some j) -
      z.matter (some i) (some j) := by
  simp only [residual,Matrix.add_apply,Matrix.sub_apply,Matrix.of_apply,Matrix.smul_apply,
    smul_eq_mul,einstein,ricci4,matter,metric4,gradient,outer]
  ring

def test (B U : ℝ) (w : X) := (z.A * z.residual B U * shape z.site.1 w).trace

def pair (w : X) (Q : Matrix3) :=
  tr (raised (upper z.site.1) (Potential.tensor w)) Q

include s p
theorem testValue (B U : ℝ) (w : X) :
    let L := shape z.site.1 w
    z.test B U w =
    2 * B * (z.pair w (ricci z.site) + (z.transported * L).trace +
      z.W.trace * (z.W * L).trace - z.pair w z.accelerationD) +
      (U - B*(z.spatialScalar + 2 * z.transported.trace + z.W.trace^2 +
        (z.W*z.W).trace - 2*z.lapN) + (scalar z.site - (z.velocity 6)^2)/2) * L.trace -
      z.pair w (outer z.site.2.1.2) := by
  simp only [test,residual,mul_sub,mul_add,Matrix.mul_smul,z.ricciMixed s p,z.left p,
    z.curvatureScalar s p,z.norm,sub_mul,add_mul,Matrix.smul_mul,one_mul,Matrix.trace_sub,
    Matrix.trace_add,Matrix.trace_smul,smul_eq_mul,pair,z.raisedTrace]

end Observer
end Gravity.ClockRecursion.Space
