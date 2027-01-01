module
public import Gravity.ClockPotentialSmooth

/-! Directional derivatives of the inverse and volume in dimension three. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff
open Jet (smooth adjoint partialGrad partialHess evaluate Triple Second)

namespace Potential
open Jet (Spatial firstJet secondJet hessianJet gradientJet)
open scoped Matrix.Norms.Operator
abbrev Mat := Matrix I I ℝ

theorem detIdentity (A : Mat) :
    HasDerivAt (fun s : ℝ => ((1 : Mat) + s • A).det) A.trace 0 := by
  have e (i j : I) :
      HasDerivAt (fun s : ℝ => ((1 : Mat) + s • A) i j) (A i j) 0 := by
    simpa using! (((hasDerivAt_id' (0:ℝ)).mul_const (A i j)).const_add ((1:Mat) i j))
  have f := ((((((e 0 0).fun_mul (e 1 1)).fun_mul (e 2 2)).fun_sub
    (((e 0 0).fun_mul (e 1 2)).fun_mul (e 2 1))).fun_sub
    (((e 0 1).fun_mul (e 1 0)).fun_mul (e 2 2))).fun_add
    (((e 0 1).fun_mul (e 1 2)).fun_mul (e 2 0))).fun_add
    (((e 0 2).fun_mul (e 1 0)).fun_mul (e 2 1))
  have a := f.fun_sub (((e 0 2).fun_mul (e 1 1)).fun_mul (e 2 0))
  convert a using 1
  · funext s
    rw [Matrix.det_fin_three]
  norm_num [Matrix.trace,Fin.sum_univ_three,Matrix.one_apply]

variable {G : Mat}

theorem jacobi (u : IsUnit G.det) (A : Mat) :
    fderiv ℝ (fun M : Mat => M.det) G A = G.det * (G⁻¹ * A).trace := by
  have a : HasDerivAt (fun t : ℝ => G + t • A) A 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const A).const_add G
  have b := (ClockLocal.det.differentiable (by simp) G).hasFDerivAt.comp_hasDerivAt_of_eq
    0 a (by simp)
  have e (t : ℝ) : (G + t • A).det = G.det * (1 + t • (G⁻¹ * A)).det := by
    rw [← Matrix.det_mul,mul_add,mul_one,Matrix.mul_smul,← mul_assoc,
      Matrix.mul_nonsing_inv _ u,one_mul]
  apply b.unique
  exact ((detIdentity (G⁻¹ * A)).const_mul G.det).congr_of_eventuallyEq
    (Filter.Eventually.of_forall e)

theorem inverseDerivative (u : IsUnit G.det) (A : Mat) :
    fderiv ℝ (fun M : Mat => M⁻¹) G A = -(G⁻¹ * A * G⁻¹) := by
  simp only [Matrix.nonsing_inv_eq_ringInverse]
  obtain ⟨v,rfl⟩ := (Matrix.isUnit_iff_isUnit_det G).mpr u
  change (fderiv ℝ (Ring.inverse : Mat → Mat) v) A = _
  refine (DFunLike.congr_fun (hasFDerivAt_ringInverse (𝕜 := ℝ) v).fderiv A).trans ?_
  rw [Ring.inverse_unit]
  rfl

def root (G : Mat) := Real.sqrt G.det

theorem volumeDerivative (h : G.PosDef) (A : Mat) :
    fderiv ℝ root G A = root G * ((G⁻¹ * A).trace / 2) := by
  have e := (ClockLocal.det.differentiable (by simp) G).hasFDerivAt.sqrt h.det_pos.ne'
  unfold root
  refine (DFunLike.congr_fun e.fderiv A).trans ?_
  change 1 / (2 * Real.sqrt G.det) * (fderiv ℝ (fun M : Mat => M.det) G A) = _
  rw [jacobi (isUnit_iff_ne_zero.mpr h.det_pos.ne')]
  have p := Real.sqrt_pos.mpr h.det_pos
  have s := Real.sq_sqrt h.det_pos.le
  field_simp
  linear_combination -(G⁻¹ * A).trace * s

end Potential
end Gravity.ClockRecursion
