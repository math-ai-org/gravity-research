module
public import Gravity.TorusSliceMatter

noncomputable section
@[expose] public section
namespace Gravity.TorusSpatialDerivative
open TorusCauchy TorusSliceDiff TorusInduced
open TorusADM (Spatial normal Shift)
open TorusParseval (Torus)
open HarmonicJets (Index)
open scoped Matrix.Norms.Operator
open scoped Matrix

open TorusGauss
open TorusCoordinates (Mat)
open scoped ContDiff

def read : Mat →L[ℝ] Spatial :=
  LinearMap.toContinuousLinearMap (𝕜 := ℝ)
    { toFun := TorusADM.space
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

def rows : (Fin 3 → Mat) →L[ℝ] Spatial :=
  LinearMap.toContinuousLinearMap (𝕜 := ℝ)
    { toFun := fun C => Matrix.of fun i j => C i 0 j.succ
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

def coord (i j : Fin 3) : Spatial →L[ℝ] ℝ :=
  (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap

def tr : Spatial →L[ℝ] ℝ :=
  (Matrix.traceLinearMap (Fin 3) ℝ ℝ).toContinuousLinearMap

variable {D : Data} (a : Regular D)
include a

theorem dq : Diff D.q :=
  fun z i => (read.hasFDerivAt.comp_hasDerivAt 0 (along a.metric z i)).differentiableAt

theorem dk : Diff D.k := by
  intro z i
  have m : DifferentiableAt ℝ (fun r => fun j => connection D j (move z i r)) 0 :=
    differentiableAt_pi.mpr fun j => a.connection j z i
  have h := (lapse a z i).differentiableAt.smul (rows.differentiableAt.comp 0 m)
  have eq : (fun r => D.k (move z i r)) =
      fun r => D.N (move z i r) • rows (fun j => connection D j (move z i r)) := by
    ext r j l
    exact (extrinsic a _ _ _).symm
  rw [eq]
  exact h

variable (z : Torus) (i : Fin 3)
theorem compatible :
    dx i D.q z = D.q z * intrinsic D i z + (intrinsic D i z)ᵀ * D.q z := by
  have e : D.q z * intrinsic D i z = Matrix.of (firstKind D z i) := by
    rw [intrinsic,← mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr
      (D.positive z).det_pos.ne'),one_mul]
  have f := congrArg Matrix.transpose e
  rw [Matrix.transpose_mul,(D.positive z).isHermitian.isSymm.eq] at f
  ext j l
  have u : dx i D.q z j l = dx i (fun y => D.q y j l) z :=
    ((coord j l).hasFDerivAt.comp_hasDerivAt 0 (along (dq a) z i)).deriv.symm
  have h (r b c : Fin 3) :
      dx r (fun y => D.q y b c) z = dx r (fun y => D.q y c b) z :=
    congrArg (fun x => dx r x z) (funext fun y => qSym D y b c)
  rw [u,e,f,Matrix.add_apply,Matrix.transpose_apply,Matrix.of_apply,Matrix.of_apply,
    firstKind,firstKind,h i j l,h l j i,h j l i]
  ring

theorem dInv :
    HasDerivAt (fun r => (D.q (move z i r))⁻¹)
      (-(intrinsic D i z * (D.q z)⁻¹ + (D.q z)⁻¹ * (intrinsic D i z)ᵀ)) 0 := by
  have u := isUnit_iff_ne_zero.mpr (D.positive z).det_pos.ne'
  have d : HasFDerivAt (fun q : Spatial => q⁻¹)
      (fderiv ℝ (fun q : Spatial => q⁻¹) (D.q z)) (D.q z) := by
    simp only [Matrix.nonsing_inv_eq_ringInverse]
    obtain ⟨v,e⟩ := (Matrix.isUnit_iff_isUnit_det _).mpr u
    rw [← e]
    exact (hasFDerivAt_ringInverse (𝕜 := ℝ) v).differentiableAt.hasFDerivAt
  have b := d.comp_hasDerivAt_of_eq 0 (along (dq a) z i) (by rw [zero])
  have e (Y : Spatial) :
      fderiv ℝ (fun q : Spatial => q⁻¹) (D.q z) Y = -((D.q z)⁻¹ * Y * (D.q z)⁻¹) := by
    simp only [Matrix.nonsing_inv_eq_ringInverse]
    obtain ⟨v,e⟩ := (Matrix.isUnit_iff_isUnit_det _).mpr u
    rw [← e]
    refine (DFunLike.congr_fun (hasFDerivAt_ringInverse (𝕜 := ℝ) v).fderiv Y).trans ?_
    rw [Ring.inverse_unit]
    rfl
  have c := e (dx i D.q z)
  conv_rhs at c => rw [compatible a,mul_add,add_mul,← mul_assoc,Matrix.nonsing_inv_mul _ u,one_mul]
  simp only [Matrix.mul_assoc,Matrix.mul_nonsing_inv _ u,Matrix.mul_one] at c
  convert b using 1 <;> try rfl
  exact c.symm

def dCov (D : Data) (z : Torus) (i : Fin 3) :=
  dx i D.k z - (intrinsic D i z)ᵀ * D.k z - D.k z * intrinsic D i z

theorem component (j l : Fin 3) : dCov D z i j l = cov D z i j l := by
  have e : dx i D.k z j l = dx i (fun y => D.k y j l) z :=
    ((coord j l).hasFDerivAt.comp_hasDerivAt 0 (along (dk a) z i)).deriv.symm
  simp only [dCov,Matrix.sub_apply,e,Matrix.mul_apply,Matrix.transpose_apply,
    cov,Finset.sum_add_distrib,mul_comm (intrinsic D i z _ l)]
  ring

theorem dShape :
    HasDerivAt (fun r => shape D (move z i r))
      ((D.q z)⁻¹ * dCov D z i - intrinsic D i z * shape D z + shape D z * intrinsic D i z) 0 := by
  have e := (dInv a z i).fun_mul (along (dk a) z i)
  simp only [zero] at e
  convert e using 1 <;> try rfl
  simp only [dCov,shape,mul_sub,neg_mul,add_mul,Matrix.mul_assoc]
  abel

end Gravity.TorusSpatialDerivative
