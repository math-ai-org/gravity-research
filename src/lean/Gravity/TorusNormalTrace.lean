module
public import Gravity.TorusShiftRate

/-! At zero contracted connection the trace of the connection
in the normal direction splits into the shift divergence and
twice the spatial trace of the second fundamental form. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusNormalTrace
open TorusConnection TorusShiftRate TorusDensitized TorusCotangent
open TorusADM (Split space Shift Spatial normal)
open TorusCoordinates (Mat)
open TorusPivot (Symmetric)
open HarmonicJets (Index)
open scoped Matrix.Norms.Operator
open scoped Matrix

def extend (Q : Spatial) := TorusCauchy.block 0 0 Q
def normalTrace (C : Tensor) (β : Shift) :=
  ∑ i, normal β i * (C i).trace
def normalTime (C : Tensor) (β : Shift) :=
  ∑ i, normal β i * ncol C β i 0

variable {G : Mat} {N : ℝ} {β : Shift}

theorem split (a : Split G N β) (s : Symmetric G) (i j : Index) :
    G⁻¹ i j = extend (space G)⁻¹ i j - normal β i * normal β j / N^2 := by
  cases i using Fin.cases with
  | zero =>
    rw [TorusADM.inverseTime a s]
    have h : extend (space G)⁻¹ 0 j = 0 := by
      cases j using Fin.cases <;> rfl
    rw [h,show normal β 0 = 1 from rfl]; ring
  | succ i =>
    cases j using Fin.cases with
    | zero =>
      rw [TorusADM.inverseSym a s _ 0,TorusADM.inverseTime a s]
      simp [normal,extend,TorusCauchy.block]
      ring
    | succ j =>
      rw [TorusADM.inverseSpace a s]
      simp [normal,extend,TorusCauchy.block]

theorem restriction (Q : Spatial) (C : Tensor) :
    (∑ i, ∑ j, extend Q j i * C i 0 j) = spatialTrace Qᵀ C := by
  simp only [Fin.sum_univ_succ (n := 3),extend,TorusCauchy.block,Matrix.of_apply,
    Fin.cons_zero,Fin.cons_succ,Pi.zero_apply,zero_mul,Finset.sum_const_zero,zero_add,
    spatialTrace,Matrix.transpose_apply]

theorem contract (a : Split G N β) (s : Symmetric G) (C : Tensor) :
    contracted G⁻¹ C 0 =
      spatialTrace (space G)⁻¹ C - normalTime C β / N^2 := by
  have b := restriction (space G)⁻¹ C
  rw [a.positive.isHermitian.isSymm.inv.eq] at b
  simp only [contracted,Matrix.mul_apply,split a s, mul_sub,Finset.sum_sub_distrib]
  congr 1
  · rw [← b]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  simp only [normalTime,ncol,Matrix.mulVec,dotProduct,Finset.mul_sum,Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem rearrange {C : Tensor} (u : TorsionFree C) (β : Shift) :
    normalTrace C β = ∑ i, ncol C β i i := by
  simp only [normalTrace,ncol,Matrix.mulVec,dotProduct,Matrix.trace,Matrix.diag_apply,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [u,mul_comm]

theorem divergence (a : Split G N β) (s : Symmetric G) {A : Tensor} (u : Sym A) :
    TorusCotangent.div G (fun i => A i.succ) =
    normalTrace (gamma G A) β - normalTime (gamma G A) β -
      N^2 * spatialTrace (space G)⁻¹ (gamma G A) := by
  rw [rearrange (torsion G u),Fin.sum_univ_succ]
  simp only [TorusCotangent.div,TorusShiftRate.derivative a s u,normalTime,
    Fin.sum_univ_succ (n := 3),normal,Fin.cons_zero,Fin.cons_succ,Pi.neg_apply,
    one_mul,neg_mul,Finset.sum_neg_distrib,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    spatialTrace,Finset.mul_sum]
  ring

theorem total (a : Split G N β) (s : Symmetric G) {A : Tensor} (u : Sym A)
    (h : contracted G⁻¹ (gamma G A) = 0) :
    normalTrace (gamma G A) β =
      TorusCotangent.div G (fun i => A i.succ) +
      2*N^2*spatialTrace (space G)⁻¹ (gamma G A) := by
  have e := contract a s (gamma G A)
  rw [h,Pi.zero_apply,eq_sub_iff_add_eq,zero_add] at e
  have b := (div_eq_iff (pow_ne_zero 2 a.lapse.ne')).mp e
  rw [divergence a s u,b]
  ring


open TorusJetCoefficients (pairing flux)
open TorusPalatini (pair)

theorem paired (B : ℝ) (M : Mat) (C : Tensor) :
    pairing (flux B C 0 0) M = B *
      ((∑ i, M i 0 * (C i).trace) - ∑ i, ∑ j, M i j * C i 0 j) := by
  change pair M _ = _
  simp only [pair,flux,Pi.zero_apply,add_zero,mul_add,mul_neg,mul_ite,mul_zero,
    Finset.sum_add_distrib,Finset.sum_neg_distrib,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true]
  simp only [mul_left_comm _ B,← Finset.mul_sum]
  ring

theorem fullPair (a : Split G N β) (s : Symmetric G) (B : ℝ) {C : Tensor}
    (h : contracted G⁻¹ C = 0) :
    pairing (flux B C 0 0) (H G) = B * H G 0 0 * normalTrace C β := by
  have z : (∑ i, ∑ j, H G i j * C i 0 j) = vol G * contracted G⁻¹ C 0 := by
    simp only [H,Matrix.smul_apply,smul_eq_mul,contracted,Matrix.mul_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [TorusADM.inverseSym a s i j]; ring
  have e (i : Index) : H G i 0 = H G 0 0 * normal β i := by
    rw [H,Matrix.smul_apply,Matrix.smul_apply,TorusADM.inverseSym a s i 0,
      TorusADM.inverseTime a s,TorusADM.inverseTime a s,show normal β 0 = 1 from rfl]
    simp only [smul_eq_mul]; ring
  rw [paired,z,h,Pi.zero_apply,mul_zero,sub_zero,normalTrace]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [e]; ring

end Gravity.TorusNormalTrace
