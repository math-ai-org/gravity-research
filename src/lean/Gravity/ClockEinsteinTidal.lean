module
public import Gravity.ClockEinsteinCurvature

/-! The normal sectional curvature. The commutator of frame vectors
contributes both a shift term and the square of the acceleration. -/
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

def accelerationD (i j : I) :=
  z.da j i + z.accel j * z.accel i - ∑ k, Γ z.site k i j * z.accel k

def normalK := curvature z.bend - z.shiftᵀ * z.K - z.K * z.shift

theorem transposeA : z.Aᵀ = z.A := by
  rw [A,Matrix.transpose_nonsing_inv,show z.qᵀ = z.q from metricSym _]

theorem transposeK : z.Kᵀ = z.K := curvatureSym _

theorem transposeKW : (z.K * z.W)ᵀ = z.K * z.W := by
  rw [W,Matrix.transpose_mul,Matrix.transpose_mul,z.transposeA,z.transposeK,Matrix.mul_assoc]

theorem normalSym : z.normalKᵀ = z.normalK := by
  rw [normalK,Matrix.transpose_sub,Matrix.transpose_sub,Matrix.transpose_mul,
    Matrix.transpose_mul,Matrix.transpose_transpose,z.transposeK,
    show (curvature z.bend)ᵀ = curvature z.bend from curvatureSym _]
  abel

include s p in
theorem tidalEq :
    Matrix.of z.tidal = z.normalK - z.K * z.W - Matrix.of z.accelerationD := by
  ext i j
  have a : (z.K * z.W) i j = (z.K * z.W) j i :=
    congrArg (fun M : Mat => M j i) z.transposeKW
  have b : (z.K * z.shift) i j = (z.shiftᵀ * z.K) j i := by
    change (z.K * z.shift)ᵀ j i = _
    rw [Matrix.transpose_mul,z.transposeK]
  have c : (z.shiftᵀ * z.K) i j = (z.K * z.shift) j i := by
    change (z.shiftᵀ * z.K)ᵀ j i = _
    rw [Matrix.transpose_mul,Matrix.transpose_transpose,z.transposeK]
  simp only [normalK,Matrix.of_apply,Matrix.sub_apply,a,b,c,tidal,component,Fintype.sum_option,
    z.extrinsic,z.intrinsic s,z.zero,z.lapse,z.unit,z.shiftTerm p,comm,accelerationD,
    mul_zero,sub_zero,zero_sub]
  simp only [Matrix.mul_apply,Matrix.transpose_apply,add_mul,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,gammaSym s _ j i]
  have e : curvature z.bend i j = curvature z.bend j i := symmetric _ _ _
  simp only [e,mul_comm (z.W _ _),mul_comm (z.shift _ i) (z.K j _)]
  ring

end Observer
end Gravity.ClockRecursion.Space
