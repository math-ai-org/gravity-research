module
public import Gravity.ClockEinsteinGauss

/-! Normal projection of the metric equation. The normal acceleration
and time derivative of extrinsic curvature cancel from this projection. -/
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

theorem contract (M : Matrix3) : tr (upper z.site.1) M = (z.A * Matrix.of M).trace := by
  simp only [tr,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.of_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [upperSym _ j i];rfl

include s in
theorem normalG :
    2 * z.einstein none none =
      tr (upper z.site.1) (ricci z.site) + z.W.trace^2 - (z.W * z.W).trace := by
  simp only [einstein,ricci4,metric4,scalarR,timeRicci,z.contract,z.spaceBlock s,
    mul_add,mul_sub,Matrix.mul_smul,Matrix.trace_add,Matrix.trace_sub,Matrix.trace_smul,
    smul_eq_mul,← Matrix.mul_assoc,W]
  ring

def equations (B U : ℝ) (i j : Index) :=
  2 * B * z.einstein i j + U * z.metric4 i j = z.matter i j

include s p
theorem normal {B U : ℝ} {P : X} (b : 0 < B)
    (r : density P = TorusADMFlux.momentum B z.q z.K)
    (l : P 6 = volumeAt z.site.1 * z.velocity 6)
    (k : canonical B U z.site P = 0) : z.equations B U none none := by
  have t := deWitt b.ne' (mixedFormula p r)
  change gravitational B z.site.1 P = B * ((z.W*z.W).trace - z.W.trace^2) at t
  have v := volPos (p := z.site) p
  have m : (P 6)^2 / (2 * volumeAt z.site.1) =
      volumeAt z.site.1 * (z.velocity 6)^2 / 2 := by
    rw [l]
    field_simp
  rw [canonical,t,m] at k
  unfold equations
  apply mul_left_cancel₀ v.ne'
  rw [mul_assoc 2 B, mul_left_comm 2 B,z.normalG s,matter,metric4,gradient,z.norm]
  unfold scalar
  linear_combination -k

end Observer
end Gravity.ClockRecursion.Space
