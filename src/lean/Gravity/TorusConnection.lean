module
public import Gravity.TorusDensitized

/-! Levi-Civita connection and the compatibility identity for the
weight-one contravariant metric. Direction is the first slot. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusConnection
open HarmonicJets (Index Vec η)
open TorusCoordinates (Mat)
open TorusPivot (Symmetric)
open TorusDensitized
open scoped Matrix.Norms.Operator
open scoped Matrix ContDiff

abbrev Tensor := Index → Mat
def Sym (A : Tensor) := ∀ i, Symmetric (A i)
def TorsionFree (C : Tensor) := ∀ i j k, C i j k = C k j i

def lower (A : Tensor) (i : Index) : Mat :=
  Matrix.of fun j k => (A i j k + A k j i - A j i k) / 2

def gamma (G : Mat) (A : Tensor) (i : Index) := G⁻¹ * lower A i
def contracted (M : Mat) (C : Tensor) : Vec := fun a => ∑ i, (C i * M) a i
def div (P : Tensor) : Vec := fun a => ∑ i, P i a i
def change (G : Mat) (A : Tensor) (i : Index) := fderiv ℝ H G (A i)
def clock (M : Mat) (P : Tensor) : Vec := -(M⁻¹ *ᵥ div P)

variable {G : Mat} {A : Tensor} {C : Tensor}

theorem transpose (s : Symmetric G) : Gᵀ = G := Matrix.ext fun i j => s j i

theorem symInv (s : Symmetric G) : Symmetric G⁻¹ := by
  have e : G⁻¹ᵀ = G⁻¹ := by rw [Matrix.transpose_nonsing_inv,transpose s]
  exact fun i j => congrArg (fun m : Mat => m j i) e

theorem symH (s : Symmetric G) : Symmetric (H G) := by
  intro i j
  simp only [H,Matrix.smul_apply,symInv s i j]

theorem torsion (G : Mat) (s : Sym A) : TorsionFree (gamma G A) := by
  intro i j k
  simp only [gamma,Matrix.mul_apply,lower,Matrix.of_apply]
  exact Finset.sum_congr rfl fun a _ => by rw [s a i k,add_comm]

theorem compatible (h : IsUnit G.det) (s : Symmetric G) (a : Sym A) (i : Index) :
    A i = G * gamma G A i + (gamma G A i)ᵀ * G := by
  have e : G * gamma G A i = lower A i := by
    rw [gamma,← mul_assoc,Matrix.mul_nonsing_inv _ h,one_mul]
  have f := congrArg Matrix.transpose e
  rw [Matrix.transpose_mul,transpose s] at f
  rw [e,f]
  ext j k
  simp only [Matrix.add_apply,Matrix.transpose_apply,lower,Matrix.of_apply]
  rw [a i k j,a k i j,a j k i]
  ring

theorem trace (h : IsUnit G.det) (s : Symmetric G) (a : Sym A) (i : Index) :
    (G⁻¹ * A i).trace / 2 = (gamma G A i).trace := by
  conv_lhs => rw [compatible h s a i]
  rw [mul_add,← mul_assoc,Matrix.nonsing_inv_mul _ h,one_mul,Matrix.trace_add,
    ← mul_assoc,Matrix.trace_mul_comm _ G,← mul_assoc,Matrix.mul_nonsing_inv _ h,one_mul,
    Matrix.trace_transpose]
  ring

theorem derivative (h : G.det < 0) (s : Symmetric G) (a : Sym A) (i : Index) :
    change G A i = (gamma G A i).trace • H G -
      (gamma G A i * H G + H G * (gamma G A i)ᵀ) := by
  rw [change,variation h,trace (unit h) s a]
  congr 1
  have e := compatible (unit h) s a i
  conv_lhs => rw [e]
  rw [H,mul_add,add_mul,Matrix.smul_mul,← mul_assoc,Matrix.nonsing_inv_mul _ (unit h),
    one_mul,Matrix.smul_mul,Matrix.mul_smul]
  simp only [mul_assoc,Matrix.mul_nonsing_inv _ (unit h),mul_one,Matrix.smul_mul]

theorem contraction (M : Mat) (t : TorsionFree C) (a : Index) :
    (∑ i, (M * (C i)ᵀ) a i) = ∑ i, (C i).trace * M a i := by
  simp only [Matrix.trace,Matrix.diag_apply,Finset.sum_mul,Matrix.mul_apply,Matrix.transpose_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [t,mul_comm]

theorem contractedDerivative (h : G.det < 0) (s : Symmetric G) (a : Sym A) :
    div (change G A) = -contracted (H G) (gamma G A) := by
  funext j
  simp only [div,derivative h s a,Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,
    smul_eq_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib,contraction _ (torsion G a),
    Pi.neg_apply,contracted]
  ring


theorem symDerivative (h : G.det < 0) (s : Symmetric G) {D : Mat} (d : Symmetric D) :
    Symmetric (fderiv ℝ H G D) := by
  have e : (fderiv ℝ H G D)ᵀ = fderiv ℝ H G D := by
    rw [variation h,Matrix.transpose_sub,Matrix.transpose_smul,transpose (symH s),
      Matrix.transpose_mul,Matrix.transpose_mul,transpose (symInv s),transpose d,transpose (symH s)]
    simp only [H,Matrix.mul_smul,Matrix.smul_mul,mul_assoc]
  exact fun i j => congrArg (fun m : Mat => m j i) e

theorem lift (h : G.det < 0) (s : Symmetric G) {D : Mat} (d : Symmetric D) :
    ∃ U : Mat, Symmetric U ∧ fderiv ℝ H G U = D :=
  ⟨_,symDerivative ((det h).trans_lt h) (symH s) d,onto h D⟩

theorem gauge (h : G.det < 0) (s : Symmetric G) (a : Sym A) :
    clock (H G) (change G A) = G *ᵥ contracted G⁻¹ (gamma G A) := by
  have scale : contracted (H G) (gamma G A) = vol G • contracted G⁻¹ (gamma G A) := by
    funext j
    simp [contracted,H,Finset.mul_sum]
  rw [clock,contractedDerivative h s a,Matrix.mulVec_neg,neg_neg,scale,inverse h,
    Matrix.smul_mulVec,Matrix.mulVec_smul,smul_smul,inv_mul_cancel₀ (positive h).ne',one_smul]
end Gravity.TorusConnection
