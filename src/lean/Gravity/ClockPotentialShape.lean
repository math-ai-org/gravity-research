module
public import Gravity.ClockPotentialMomenta
public import Gravity.TorusADMFlux

/-! Rewriting the trace and the double index raising in matrix notation. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff
open Jet (smooth adjoint partialGrad partialHess evaluate Triple Second)

namespace Potential
open Jet (Spatial firstJet secondJet hessianJet gradientJet)
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {π : B →L[ℝ] Site} {C : Coefficients} {H : B → X → ℝ} {q : SectionData B}
variable {Ω : Set B} {z y : B}
open scoped Matrix
variable {u w : X}

def curvature (w : X) : Mat := Matrix.of (tensor w)
def shape (u w : X) := (metric u)⁻¹ * curvature w
def mixed (u P : X) := (volumeAt u)⁻¹ • (density P * metric u)

theorem curvatureSym (w : X) : (curvature w).IsSymm := by
  ext i j
  exact symmetric w j i

theorem shapeTrace (u w : X) : (shape u w).trace = tr (upper u) (tensor w) := by
  simp only [Matrix.trace,Matrix.diag_apply,shape,Matrix.mul_apply,curvature,Matrix.of_apply,
    tr,upper]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [symmetric w j i]

theorem doubleRaise (u w : X) (i j : I) :
    (shape u w * (metric u)⁻¹) i j = raised (upper u) (tensor w) i j := by
  simp only [shape,curvature,Matrix.mul_apply,Matrix.of_apply,Finset.sum_mul,raised]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  change upper u i a * tensor w a b * upper u b j = _
  rw [upperSym u b j,mul_right_comm]

theorem shapeSquare (u w : X) :
    (shape u w * shape u w).trace = normSq (upper u) (tensor w) := by
  have e : shape u w * shape u w = (shape u w * (metric u)⁻¹) * curvature w :=
    (Matrix.mul_assoc _ _ _).symm
  rw [e]
  simp only [Matrix.trace,Matrix.diag_apply,normSq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply]
  exact Finset.sum_congr rfl fun j _ => by
    rw [doubleRaise,curvature,Matrix.of_apply,symmetric w j i]

theorem mixedFormula {b : ℝ} {P : X} (h : (metric u).PosDef)
    (d : density P = TorusADMFlux.momentum b (metric u) (curvature w)) :
    mixed u P = b • (shape u w - (shape u w).trace • (1 : Mat)) := by
  have r : volumeAt u ≠ 0 := (Real.sqrt_pos.mpr h.det_pos).ne'
  rw [mixed,d,TorusADMFlux.momentum,Matrix.smul_mul,sub_mul,Matrix.mul_assoc,
    Matrix.smul_mul,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.det_pos.ne'),mul_one,
    smul_smul]
  change ((volumeAt u)⁻¹ * (b * volumeAt u)) • _ = _
  rw [mul_comm b,inv_mul_cancel_left₀ r]
  rfl

end Potential
end Gravity.ClockRecursion
