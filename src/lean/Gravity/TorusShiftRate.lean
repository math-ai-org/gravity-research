module
public import Gravity.TorusPointMomentum

/-! Differentiate the shift obtained from the metric, then use
metric compatibility to write its divergence in the connection. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusShiftRate
open TorusCotangent TorusTranslationForm TorusConnection TorusDensitized
open TorusCoordinates (Mat)
open TorusADM (space Shift Spatial Split normal)
open TorusPivot (Symmetric)
open HarmonicJets (Index Vec)
open scoped Matrix.Norms.Operator
open scoped Matrix ContDiff Topology

variable {G : Mat} {N : ℝ} {β : Shift}

theorem equation (a : Split G N β) (U : Mat) (i : Fin 3) :
    (space G *ᵥ fderiv ℝ shift G U) i = (U *ᵥ normal β) i.succ := by
  let f (t : ℝ) := G + t • U
  have z : f 0 = G := by simp [f]
  have l : HasDerivAt f U 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const U).const_add G
  have p := a.positive.isUnit
  have m := ((smoothShift p).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 l z.symm
  have w (j k : Index) : HasDerivAt (fun t => f t j k) (U j k) 0 :=
    (entry j k).hasFDerivAt.comp_hasDerivAt 0 l
  have b (j : Fin 3) : HasDerivAt (fun t => shift (f t) j) (fderiv ℝ shift G U j) 0 :=
    (ContinuousLinearMap.proj j : Shift →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 m
  have c : ∀ᶠ t in 𝓝 (0:ℝ), IsUnit (space (f t)) :=
    (smoothSpace.continuous.continuousAt.comp l.continuousAt)
      (Units.isOpen.mem_nhds (show IsUnit (space (f 0)) by rw [z]; exact p))
  have e : (fun t => ∑ j : Fin 3, f t i.succ j.succ * shift (f t) j) =ᶠ[𝓝 (0:ℝ)]
      (fun t => f t i.succ 0) := by
    filter_upwards [c] with t ht
    change (space (f t) *ᵥ shift (f t)) i = _
    rw [shift,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp ht),Matrix.one_mulVec]
  have y := HasDerivAt.fun_sum (u := Finset.univ)
    fun (j : Fin 3) _ => (w i.succ j.succ).fun_mul (b j)
  have r := (y.congr_of_eventuallyEq e.symm).unique (w i.succ 0)
  simp only [z,readShift a,Finset.sum_add_distrib] at r
  change (∑ j : Fin 3, G i.succ j.succ * fderiv ℝ shift G U j) =
    ∑ j, U i.succ j * normal β j
  conv_rhs => rw [Fin.sum_univ_succ]
  simp only [normal,Fin.cons_zero,Fin.cons_succ,mul_one,Pi.neg_apply,mul_neg,
    Finset.sum_neg_distrib]
  linarith

def ncol (C : Tensor) (β : Shift) (i : Index) : Vec := C i *ᵥ normal β
def spatialTrace (Q : Spatial) (C : Tensor) :=
  ∑ i : Fin 3, ∑ j : Fin 3, Q i j * C i.succ 0 j.succ

theorem resolve (a : Split G N β) (w : Vec) (i : Fin 3) :
    ∑ j : Fin 3, (space G)⁻¹ i j * (G *ᵥ w) j.succ = w i.succ + β i * w 0 := by
  let x : Shift := fun j => w j.succ + β j * w 0
  have e (j : Fin 3) : (G *ᵥ w) j.succ = (space G *ᵥ x) j := by
    change (∑ k, G j.succ k * w k) = _
    rw [Fin.sum_univ_succ,a.shift]
    simp only [Matrix.mulVec,dotProduct,space,Matrix.submatrix_apply,x,mul_add,
      Finset.sum_add_distrib,Finset.sum_mul,mul_assoc]
    rw [add_comm]
  simp only [e]
  change ((space G)⁻¹ *ᵥ space G *ᵥ x) i = _
  rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr
    a.positive.det_pos.ne'),Matrix.one_mulVec]

theorem derivative (a : Split G N β) (s : Symmetric G) {A : Tensor} (u : Sym A) (k : Index)
    (i : Fin 3) : fderiv ℝ shift G (A k) i =
      ncol (gamma G A) β k i.succ + β i * ncol (gamma G A) β k 0 -
      N^2 * ∑ j : Fin 3, (space G)⁻¹ i j * gamma G A k 0 j.succ := by
  let C := gamma G A
  have e (j : Fin 3) : (space G *ᵥ fderiv ℝ shift G (A k)) j =
      (G *ᵥ ncol C β k) j.succ - N^2 * C k 0 j.succ := by
    rw [equation a,compatible (TorusADM.invertible a s) s u,Matrix.add_mulVec,
      ← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,TorusADM.normalValue a s]
    simp only [ncol,C,Pi.add_apply,Matrix.mulVec,dotProduct,Matrix.transpose_apply,
      Pi.single_apply,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    ring
  have b := resolve a (ncol C β k) i
  have r := congrArg (fun v : Shift => ((space G)⁻¹ *ᵥ v) i)
    (funext e)
  rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr
    a.positive.det_pos.ne'),Matrix.one_mulVec] at r
  rw [r]
  change (∑ j : Fin 3, (space G)⁻¹ i j *
    ((G *ᵥ ncol C β k) j.succ - N^2 * C k 0 j.succ)) = _
  simp only [mul_sub,Finset.sum_sub_distrib,b,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

end Gravity.TorusShiftRate
