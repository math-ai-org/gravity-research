module
public import Gravity.ClockEinsteinMixed

/-! Normal derivatives in coordinate components and Lie derivatives
of mixed tensors. W is q⁻¹K. -/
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

def rateW := z.A * curvature z.bend - z.A * z.normalQ * z.W

def transported := z.A * z.normalK - (2:ℝ) • (z.W * z.W)

include p
theorem left : z.A * z.q = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr p.det_pos.ne')

theorem right : z.q * z.A = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr p.det_pos.ne')

theorem lowerW : z.q * z.W = z.K := by
  rw [W,← Matrix.mul_assoc,z.right p,one_mul]

theorem rateEq :
    z.rateW = z.transported + z.W * z.shift - z.shift * z.W := by
  have v : z.A * (z.shiftᵀ * z.q) * z.W = z.A * (z.shiftᵀ * z.K) := by
    rw [Matrix.mul_assoc,Matrix.mul_assoc _ z.q,z.lowerW p]
  have u : z.A * (z.q * z.shift) * z.W = z.shift * z.W := by
    rw [← Matrix.mul_assoc z.A z.q,z.left p,one_mul]
  have e : z.A * (z.K * z.shift) = z.W * z.shift := (Matrix.mul_assoc _ _ _).symm
  simp only [rateW,normalQ,transported,normalK,mul_add,add_mul,mul_sub,v,u,e,
    Matrix.mul_smul,Matrix.smul_mul]
  change z.A * curvature z.bend - ((2:ℝ) • (z.W*z.W) + _ + _) = _
  abel

theorem traceQ :
    (z.A * z.normalQ).trace / 2 = z.W.trace + z.shift.trace := by
  have e : (z.A * (z.q * z.shift)).trace = z.shift.trace := by
    rw [← Matrix.mul_assoc,z.left p,one_mul]
  have v : (z.A * (z.shiftᵀ * z.q)).trace = z.shift.trace := by
    rw [Matrix.trace_mul_cycle',← Matrix.mul_assoc,z.right p,one_mul,Matrix.trace_transpose]
  simp only [normalQ,mul_add,Matrix.trace_add,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,e,v,W]
  ring

theorem reverseRate :
    rev z.rateW = rev z.transported + rev z.W * z.shift - z.shift * rev z.W := by
  rw [z.rateEq p]
  simp only [rev,Matrix.trace_sub,Matrix.trace_add,Matrix.trace_mul_comm z.shift z.W,
    add_sub_cancel_right,mul_sub,sub_mul,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one]
  abel

end Observer
end Gravity.ClockRecursion.Space
