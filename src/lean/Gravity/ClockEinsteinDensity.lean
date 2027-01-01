module
public import Gravity.ClockEinsteinTransport

/-! Lie derivative of a weight-one contravariant density and of
a scalar momentum. The shift derivative cancels in the physical rate. -/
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

def piRate (P D : Mat) :=
  D + z.shift * P + P * z.shiftᵀ - z.shift.trace • P

def scalarRate (P D : ℝ) := D - z.shift.trace * P

def tensor := rev z.transported + z.W.trace • rev z.W - (2:ℝ) • (rev z.W * z.W)

theorem scalarCancel {P D r : ℝ} (e : P = r * z.velocity 6)
    (t : D = r * (z.W.trace + z.shift.trace) * z.velocity 6 + r * z.bend 6) :
    z.scalarRate P D = r * (z.bend 6 + z.W.trace * z.velocity 6) := by
  rw [scalarRate,t,e]
  ring

include p in
theorem cancel {P D : Mat} {r : ℝ}
    (e : P * z.q = r • rev z.W)
    (t : D * z.q + P * z.normalQ =
      ((z.W.trace + z.shift.trace) * r) • rev z.W + r • rev z.rateW) :
    z.piRate P D * z.q = r • z.tensor := by
  have b : P * z.K = r • (rev z.W * z.W) := by
    rw [← z.lowerW p,← Matrix.mul_assoc,e,Matrix.smul_mul]
  have f : P * (z.q*z.shift) = r • (rev z.W * z.shift) := by
    rw [← Matrix.mul_assoc,e,Matrix.smul_mul]
  rw [normalQ,mul_add,mul_add,Matrix.mul_smul,b,f,z.reverseRate p] at t
  rw [piRate,sub_mul,add_mul,add_mul,Matrix.mul_assoc z.shift,Matrix.mul_assoc P,
    Matrix.smul_mul,e,Matrix.mul_smul,eq_sub_of_add_eq t,tensor]
  simp only [smul_sub,smul_add,smul_smul,add_mul,add_smul,mul_comm r]
  abel

end Observer
end Gravity.ClockRecursion.Space
