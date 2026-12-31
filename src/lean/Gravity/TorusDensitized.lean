module
public import Gravity.TorusCurrent
public import Gravity.NormalVariation
public import Mathlib.Analysis.Matrix.Normed

/-! In four dimensions the densitized inverse is a smooth involution
on the open set of negative determinant. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusDensitized
open HarmonicJets (Index)
open TorusCoordinates (Mat)
open scoped Matrix.Norms.Operator
open scoped Matrix ContDiff Topology

def vol (G : Mat) := Real.sqrt (-G.det)
def H (G : Mat) := vol G • G⁻¹
def entry (i j : Index) : Mat →L[ℝ] ℝ := (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap

theorem smoothDet : ContDiff ℝ ∞ (fun G : Mat => G.det) := by
  simp only [Matrix.det_apply']
  have d (i j : Index) : ContDiff ℝ ∞ (fun G : Mat => G i j) := (entry i j).contDiff
  have e (G : Mat) (i j : Index) : G i j = entry i j G := rfl
  simp only [e]
  fun_prop

variable {G : Mat}

theorem smoothInv (h : IsUnit G.det) : ContDiffAt ℝ ∞ (fun A : Mat => A⁻¹) G := by
  simp only [Matrix.nonsing_inv_eq_ringInverse]
  obtain ⟨u,rfl⟩ := (Matrix.isUnit_iff_isUnit_det G).mpr h
  exact contDiffAt_ringInverse ℝ u

theorem unit (h : G.det < 0) : IsUnit G.det := isUnit_iff_ne_zero.mpr h.ne

theorem positive (h : G.det < 0) : 0 < vol G := Real.sqrt_pos.mpr (neg_pos.mpr h)

theorem smooth (h : G.det < 0) : ContDiffAt ℝ ∞ H G :=
  (smoothDet.contDiffAt.neg.sqrt (neg_ne_zero.mpr h.ne)).smul (smoothInv (unit h))

theorem det (h : G.det < 0) : (H G).det = G.det := by
  rw [H,Matrix.det_smul,Matrix.det_nonsing_inv,Ring.inverse_eq_inv]
  have p := Real.sq_sqrt (neg_nonneg.mpr h.le)
  change vol G ^ 2 = -G.det at p
  change vol G ^ 4 * G.det⁻¹ = _
  change vol G ^ (2*2) * G.det⁻¹ = _
  rw [pow_mul,p,neg_sq,sq,mul_inv_cancel_right₀ h.ne]

theorem inverse (h : G.det < 0) : (H G)⁻¹ = (vol G)⁻¹ • G := by
  apply Matrix.inv_eq_right_inv
  rw [H,Matrix.smul_mul,Matrix.mul_smul,Matrix.nonsing_inv_mul _ (unit h),
    smul_smul,mul_inv_cancel₀ (positive h).ne',one_smul]

theorem involution (h : G.det < 0) : H (H G) = G := by
  have v : vol (H G) = vol G := by rw [vol,vol,det h]
  change vol (H G) • (H G)⁻¹ = _
  rw [v,inverse h,smul_smul,mul_inv_cancel₀ (positive h).ne',one_smul]

theorem onto (h : G.det < 0) (Y : Mat) :
    fderiv ℝ H G (fderiv ℝ H (H G) Y) = Y := by
  have l : (H ∘ H) =ᶠ[𝓝 (H G)] id := by
    have n : (H G).det < 0 := (det h).trans_lt h
    filter_upwards [smoothDet.continuous.continuousAt.eventually (gt_mem_nhds n)] with x hx
    exact involution hx
  have a : DifferentiableAt ℝ H (H (H G)) := by
    rw [involution h]
    exact (smooth h).differentiableAt (by simp)
  have b : DifferentiableAt ℝ H (H G) := (smooth ((det h).trans_lt h)).differentiableAt (by simp)
  have e := (fderiv_comp (H G) a b).symm.trans (l.fderiv_eq (𝕜 := ℝ))
  rw [involution h,fderiv_id] at e
  exact DFunLike.congr_fun e Y


theorem jacobi (u : IsUnit G.det) (A : Mat) :
    fderiv ℝ (fun M : Mat => M.det) G A = G.det * (G⁻¹ * A).trace := by
  have a : HasDerivAt (fun t : ℝ => G + t • A) A 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const A).const_add G
  have b := (smoothDet.differentiable (by simp) G).hasFDerivAt.comp_hasDerivAt_of_eq
    0 a (by simp)
  have e (t : ℝ) : (G + t • A).det = G.det * (1 + t • (G⁻¹ * A)).det := by
    rw [← Matrix.det_mul,mul_add,mul_one,Matrix.mul_smul,← mul_assoc,
      Matrix.mul_nonsing_inv _ u,one_mul]
  apply b.unique
  exact ((NormalVariation.jacobi (G⁻¹ * A)).const_mul G.det).congr_of_eventuallyEq
    (Filter.Eventually.of_forall e)

theorem inverseDerivative (u : IsUnit G.det) (A : Mat) :
    fderiv ℝ (fun M : Mat => M⁻¹) G A = -(G⁻¹ * A * G⁻¹) := by
  simp only [Matrix.nonsing_inv_eq_ringInverse]
  obtain ⟨v,rfl⟩ := (Matrix.isUnit_iff_isUnit_det G).mpr u
  change (fderiv ℝ (Ring.inverse : Mat → Mat) v) A = _
  refine (DFunLike.congr_fun (hasFDerivAt_ringInverse (𝕜 := ℝ) v).fderiv A).trans ?_
  rw [Ring.inverse_unit]
  rfl

theorem volumeDerivative (h : G.det < 0) (A : Mat) :
    fderiv ℝ vol G A = vol G * ((G⁻¹ * A).trace / 2) := by
  have e := (smoothDet.differentiable (by simp) G).hasFDerivAt.neg.sqrt (neg_ne_zero.mpr h.ne)
  unfold vol
  refine (DFunLike.congr_fun e.fderiv A).trans ?_
  change 1 / (2 * Real.sqrt (-G.det)) * -(fderiv ℝ (fun M : Mat => M.det) G A) = _
  rw [jacobi (unit h)]
  have p : 0 < Real.sqrt (-G.det) := positive h
  have s := Real.sq_sqrt (neg_nonneg.mpr h.le)
  field_simp
  linear_combination -(G⁻¹ * A).trace * s

theorem variation (h : G.det < 0) (A : Mat) :
    fderiv ℝ H G A = ((G⁻¹ * A).trace / 2) • H G - (H G * A * G⁻¹) := by
  have v : DifferentiableAt ℝ vol G :=
    (smoothDet.contDiffAt.neg.sqrt (neg_ne_zero.mpr h.ne)).differentiableAt (by simp)
  have k := (smoothInv (unit h)).differentiableAt (by simp)
  change fderiv ℝ (fun M : Mat => vol M • M⁻¹) G A = _
  refine (DFunLike.congr_fun (fderiv_fun_smul v k) A).trans ?_
  change vol G • (fderiv ℝ (fun M : Mat => M⁻¹) G A) + (fderiv ℝ vol G A) • G⁻¹ = _
  rw [inverseDerivative (unit h),volumeDerivative h,H,Matrix.smul_mul,Matrix.smul_mul,
    smul_neg,sub_eq_add_neg,mul_smul,smul_comm,add_comm]
end Gravity.TorusDensitized
