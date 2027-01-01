module
public import Gravity.ClockEulerCurvature

/-! Change of the mixed momentum at fixed canonical covector. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion.Space
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff Matrix Matrix.Norms.Operator
open Potential
open Jet (smooth Triple Quad)
open Gravity.ClockRecursion.Potential.Normal (Γ ricci compatible gammaSym)
variable {u w P v : X} {B U : ℝ}

def traceLinear : Mat →L[ℝ] ℝ := (Matrix.traceLinearMap I ℝ ℝ).toContinuousLinearMap

theorem traceLineAt {F : ℝ → Mat} {D : Mat} (e : HasDerivAt F D 0) :
    HasDerivAt (fun t : ℝ => (F t).trace) D.trace 0 :=
  traceLinear.hasFDerivAt.comp_hasDerivAt 0 e

def mixedRate (u P w : X) : Mat :=
  (2:ℝ) • (mixed u P * shape u w) - (shape u w).trace • mixed u P

theorem mixedLine (e : (metric u).PosDef) (P w : X) :
    HasDerivAt (fun t : ℝ => mixed (u+t • w) P) (mixedRate u P w) 0 := by
  have l : volumeAt u ≠ 0 := (Real.sqrt_pos.mpr e.det_pos).ne'
  have r := (volumeLine e w).inv (by simpa using l)
  have z := r.smul ((metricLine u w).const_mul (density P))
  have m : metric w = (2:ℝ) • curvature w := rfl
  have c : -(volumeAt u * (shape u w).trace) / volumeAt u ^ 2 =
      -((shape u w).trace * (volumeAt u)⁻¹) := by field_simp
  simp only [Pi.inv_apply,zero_smul,add_zero,m,c] at z
  unfold shape at z
  have k : density P * metric u * (metric u)⁻¹ = density P := by
    rw [Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr e.det_pos.ne'),mul_one]
  unfold mixedRate mixed shape
  simpa only [Matrix.smul_mul,← Matrix.mul_assoc,k,Matrix.mul_smul,smul_smul,
    neg_smul,sub_eq_add_neg,mul_comm (volumeAt u)⁻¹ (2:ℝ),add_comm] using! z

theorem squareTrace {F : ℝ → Mat} {D : Mat} (e : HasDerivAt F D 0) :
    HasDerivAt (fun t : ℝ => (F t * F t).trace) (2*(F 0 * D).trace) 0 := by
  have l := traceLineAt (e.fun_mul e)
  rw [Matrix.trace_add,Matrix.trace_mul_comm D,← two_mul] at l
  exact l

end Gravity.ClockRecursion.Space
