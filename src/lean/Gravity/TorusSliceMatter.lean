module
public import Gravity.TorusGaussTrace

noncomputable section
@[expose] public section
namespace Gravity.TorusSliceMatter
open TorusCauchy TorusSliceDiff TorusInduced
open TorusADM (Spatial normal Shift)
open TorusParseval (Torus)
open HarmonicJets (Index)
open scoped Matrix.Norms.Operator
open scoped Matrix

open TorusGaussTrace
open TorusSpatialConstraint (matter)
open HarmonicJets (Vec)

variable (D : Data) (z : Torus)
def volume := Real.sqrt (D.q z).det
def grad : Shift := fun i => dx i D.φ z
def velocity := D.π z / volume D z
def source := matter (metric D z)⁻¹ (gradient D z)
def norm := grad D z ⬝ᵥ (D.q z)⁻¹ *ᵥ grad D z

theorem positive : 0 < volume D z := Real.sqrt_pos.mpr (D.positive z).det_pos

theorem shift (w : Vec) : alongNormal D z w = normal (D.β z) ⬝ᵥ w := by
  simp only [alongNormal,normal,dotProduct,Fin.sum_univ_succ (n := 3),Fin.cons_zero,
    Fin.cons_succ,Pi.neg_apply,one_mul,neg_mul,Finset.sum_neg_distrib,sub_eq_add_neg]

theorem normalGrad : alongNormal D z (gradient D z) = D.N z * velocity D z := by
  simp only [alongNormal,gradient,Fin.cons_zero,Fin.cons_succ,dotProduct,add_sub_cancel_right,
    velocity,volume,mul_div_assoc]

theorem time : ((metric D z)⁻¹ *ᵥ gradient D z) 0 = -(velocity D z) / D.N z := by
  have e := normalGrad D z
  rw [shift] at e
  have a := D.lapse z
  simp only [Matrix.mulVec,dotProduct,TorusADM.inverseTime (split D z) (symmetry D z),
    div_mul_eq_mul_div,← Finset.sum_div,neg_mul,Finset.sum_neg_distrib]
  rw [← dotProduct,e]
  field_simp

theorem square : gradient D z ⬝ᵥ (metric D z)⁻¹ *ᵥ gradient D z =
    norm D z - velocity D z ^ 2 := by
  let w := gradient D z
  let n := normal (D.β z)
  have e : w ⬝ᵥ (metric D z)⁻¹ *ᵥ w =
      w ⬝ᵥ TorusNormalTrace.extend (D.q z)⁻¹ *ᵥ w - (n ⬝ᵥ w)^2 / (D.N z)^2 := by
    simp only [Matrix.mulVec,dotProduct,TorusNormalTrace.split (split D z) (symmetry D z),
      sub_mul,mul_sub,Finset.sum_sub_distrib]
    congr 1
    rw [sq (∑ i, n i * w i),Finset.sum_mul,Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Finset.mul_sum,Finset.mul_sum,Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by unfold n;ring
  have r : w ⬝ᵥ TorusNormalTrace.extend (D.q z)⁻¹ *ᵥ w = norm D z := by
    simp only [TorusNormalTrace.extend,block,Matrix.mulVec,dotProduct,
      Fin.sum_univ_succ (n := 3),Matrix.of_apply,Fin.cons_zero,Fin.cons_succ,
      Pi.zero_apply,zero_mul,Finset.sum_const_zero,zero_add,mul_zero]
    rfl
  have b : n ⬝ᵥ w = D.N z * velocity D z := (shift D z w).symm.trans (normalGrad D z)
  have p := D.lapse z
  rw [e,r,b,mul_pow,mul_div_cancel_left₀ _ (pow_ne_zero 2 p.ne')]

theorem momentum (i : Fin 3) :
    -D.N z * source D z i.succ = velocity D z * grad D z i := by
  simp only [source,matter,time,Fin.succ_ne_zero,ite_false,zero_div,sub_zero]
  have p := D.lapse z
  change _ * (_ * grad D z i) = _
  field_simp

theorem energy :
    -2 * alongNormal D z (source D z) = norm D z + velocity D z ^ 2 := by
  have g : alongNormal D z (source D z) =
      (-(velocity D z) / D.N z) * alongNormal D z (gradient D z) -
        (norm D z - velocity D z ^ 2)/2 := by
    simp only [alongNormal,source,matter,time,square,Fin.succ_ne_zero,ite_false,ite_true,
      zero_div,sub_zero,mul_sub,Finset.mul_sum]
    simp only [mul_left_comm (D.β z _)]
    ring
  have p := D.lapse z
  rw [g,normalGrad]
  field_simp
  ring

end Gravity.TorusSliceMatter
