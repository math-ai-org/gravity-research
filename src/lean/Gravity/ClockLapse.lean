module
public import Gravity.TorusPhysicalMomentum

/-! Vertical ADM variations. Changing the lapse and shift at fixed
spatial metric amounts to changing just the time column of a frame. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockADM
open TorusConnection TorusShiftRate TorusDensitized TorusCotangent TorusNormalTrace
open TorusJetCoefficients (pairing flux)
open TorusADM (Split space Shift Spatial normal)
open TorusCoordinates (Mat)
open TorusPivot (Symmetric)
open HarmonicJets (Index Vec)
open scoped Matrix.Norms.Operator Matrix ContDiff Topology
variable {G : Mat} {N : ℝ} {β : Shift} {A C : Tensor}

def column (v : Vec) : Mat := Matrix.of fun i j => if j = 0 then v i else 0

def vertical (G : Mat) (v : Vec) := G * column v + (column v)ᵀ * G

theorem verticalSym (s : Symmetric G) (v : Vec) : (vertical G v).IsSymm := by
  change (vertical G v)ᵀ = _
  rw [vertical,Matrix.transpose_add,Matrix.transpose_mul,Matrix.transpose_mul,
    Matrix.transpose_transpose,TorusConnection.transpose s,add_comm]

theorem variation (h : G.det < 0) (R : Mat) :
    fderiv ℝ H G (G * R + Rᵀ * G) =
      R.trace • H G - (R * H G + H G * Rᵀ) := by
  have e : (G⁻¹ * (G * R + Rᵀ * G)).trace / 2 = R.trace := by
    rw [mul_add,← mul_assoc,Matrix.nonsing_inv_mul _ (unit h),one_mul,Matrix.trace_add,
      ← mul_assoc,Matrix.trace_mul_comm _ G,← mul_assoc,Matrix.mul_nonsing_inv _ (unit h),one_mul,
      Matrix.trace_transpose]
    ring
  rw [TorusDensitized.variation h,e,H,mul_add,add_mul,Matrix.smul_mul,← mul_assoc,
    Matrix.nonsing_inv_mul _ (unit h),one_mul,Matrix.smul_mul,Matrix.mul_smul]
  simp only [mul_assoc,Matrix.mul_nonsing_inv _ (unit h),mul_one,Matrix.smul_mul]

theorem timeRow (a : Split G N β) (s : Symmetric G) (i : Index) :
    H G 0 i = H G 0 0 * normal β i := by
  rw [H,Matrix.smul_apply,Matrix.smul_apply,TorusADM.inverseTime a s,TorusADM.inverseTime a s,
    show normal β 0 = 1 from rfl]
  simp only [smul_eq_mul]; ring

theorem density (a : Split G N β) (s : Symmetric G) (v : Vec) (i j : Index) :
    fderiv ℝ H G (vertical G v) i j =
      v 0 * H G i j - (v i * (H G 0 0 * normal β j) + H G 0 0 * normal β i * v j) := by
  rw [vertical,variation (negative a s)]
  have c : (column v).trace = v 0 := by simp [Matrix.trace,Matrix.diag_apply,column]
  rw [c,Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,
    Matrix.mul_apply]
  simp only [column,Matrix.of_apply,Matrix.transpose_apply,ite_mul,mul_ite,zero_mul,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [symH s i 0,timeRow a s i,timeRow a s j]

theorem timeColumn (a : Split G N β) (s : Symmetric G) (v : Vec) (i : Index) :
    fderiv ℝ H G (vertical G v) i 0 = -H G 0 0 * v i := by
  rw [density a s,symH s i 0,timeRow a s i,show normal β 0 = 1 from rfl]
  ring

end Gravity.ClockADM
