module
public import Gravity.GraphApparatus
public import Gravity.TorusCauchyLimit

/-! Cotangent lift of the ADM spatial components, with lapse and
shift held fixed. The q-dependent boundary translation is evaluated
before any use of a gravitational field equation. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusCotangent
open TorusCoordinates (Mat)
open TorusADM (Split Shift Spatial space)
open TorusDensitized (H vol)
open TorusPivot (Symmetric)
open HarmonicJets (Index)
open scoped Matrix.Norms.Operator
open scoped Matrix ContDiff Topology

def axes (β : Shift) : Matrix (Fin 3) Index ℝ := Matrix.of fun i =>
  Fin.cons (β i) ((1:Spatial) i)

def lift (β : Shift) (Y : Spatial) : Mat := (axes β)ᵀ * Y * axes β
def includeQ (Q : Spatial) : Matrix Index (Fin 3) ℝ :=
  Matrix.of (Fin.cons 0 (fun i => Q i))

def shift (G : Mat) := (space G)⁻¹ *ᵥ fun i : Fin 3 => G i.succ 0

def div (G : Mat) (d : Fin 3 → Mat) :=
  ∑ i, fderiv ℝ shift G (d i) i

def boundary (B : ℝ) (G : Mat) (b : ℝ) := B * H G 0 0 * b

variable {G : Mat} {N : ℝ} {β : Shift}

theorem readShift (a : Split G N β) : shift G = β := by
  have e : (fun i : Fin 3 => G i.succ 0) = space G *ᵥ β := funext a.shift
  rw [shift,e,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr a.positive.det_pos.ne'),Matrix.one_mulVec]

theorem volEq (a : Split G N β) (s : Symmetric G) :
    vol G = N * Real.sqrt (space G).det := by
  rw [vol,TorusADM.determinant a s,neg_mul,neg_neg,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq a.lapse.le]

theorem ratio (a : Split G N β) (s : Symmetric G) :
    H G 0 0 = -Real.sqrt (space G).det / N := by
  rw [H,Matrix.smul_apply,smul_eq_mul,volEq a s,TorusADM.inverseTime a s]
  have p := a.lapse
  simp only [TorusADM.normal,Fin.cons_zero]
  field_simp

theorem negative (a : Split G N β) (s : Symmetric G) : G.det < 0 := by
  rw [TorusADM.determinant a s,neg_mul]
  exact neg_neg_of_pos (mul_pos (pow_pos a.lapse _) a.positive.det_pos)

theorem axisPair (a : Split G N β) (s : Symmetric G) :
    G⁻¹ * (axes β)ᵀ = includeQ (space G)⁻¹ := by
  ext i j
  rw [Matrix.mul_apply,Fin.sum_univ_succ]
  simp only [Matrix.transpose_apply,axes,Matrix.of_apply,Fin.cons_zero,Fin.cons_succ,
    Matrix.one_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  cases i using Fin.cases with
  | zero =>
    rw [TorusADM.inverseTime a s,TorusADM.inverseTime a s]
    simp [TorusADM.normal,includeQ]
    ring
  | succ i =>
    rw [TorusADM.inverseSym a s _ 0,TorusADM.inverseTime a s,TorusADM.inverseSpace a s]
    simp [TorusADM.normal,includeQ]
    ring

theorem gram (a : Split G N β) (s : Symmetric G) :
    axes β * G⁻¹ * (axes β)ᵀ = (space G)⁻¹ := by
  rw [Matrix.mul_assoc,axisPair a s]
  ext i j
  rw [Matrix.mul_apply,Fin.sum_univ_succ]
  simp [includeQ,axes,Matrix.one_apply]

theorem trace (a : Split G N β) (s : Symmetric G) (Y : Spatial) :
    (G⁻¹ * lift β Y).trace = ((space G)⁻¹ * Y).trace := by
  rw [lift,← Matrix.mul_assoc,Matrix.trace_mul_comm,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,gram a s]

theorem product (a : Split G N β) (s : Symmetric G) (Y : Spatial) :
    G⁻¹ * lift β Y * G⁻¹ = includeQ (space G)⁻¹ * Y * (includeQ (space G)⁻¹)ᵀ := by
  have e : (G⁻¹)ᵀ = G⁻¹ := Matrix.ext fun i j => TorusADM.inverseSym a s j i
  rw [lift,← axisPair a s,Matrix.transpose_mul,Matrix.transpose_transpose,e]
  simp only [Matrix.mul_assoc]

theorem exactDerivative (a : Split G N β) (s : Symmetric G) (Y : Spatial) (B b : ℝ) :
    fderiv ℝ (fun M => boundary B M b) G (lift β Y) =
      -B * Real.sqrt (space G).det / (2*N) * ((space G)⁻¹ * Y).trace * b := by
  have d := (TorusDensitized.smooth (negative a s)).differentiableAt (by simp)
  have c := (((TorusDensitized.entry 0 0).hasFDerivAt.comp G d.hasFDerivAt).const_mul B).mul_const b
  refine (DFunLike.congr_fun c.fderiv (lift β Y)).trans ?_
  change b * (B * (fderiv ℝ H G (lift β Y)) 0 0) = _
  rw [TorusDensitized.variation (negative a s),trace a s]
  have z : (H G * lift β Y * G⁻¹) 0 0 = 0 := by
    rw [H,Matrix.smul_mul,Matrix.smul_mul,product a s,Matrix.smul_apply,Matrix.mul_apply]
    simp [includeQ]
  rw [Matrix.sub_apply,z,sub_zero,Matrix.smul_apply,smul_eq_mul,ratio a s]
  ring

end Gravity.TorusCotangent
