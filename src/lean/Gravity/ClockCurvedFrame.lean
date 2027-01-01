module
public import Gravity.ClockCurvedSymbol

/-! Evaluate the full coordinate density on a lapse that vanishes at
the evaluation point. Neither curvature nor the scalar Hessian is fixed. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockKinetic.Jet
open MeasureTheory Filter Topology Set
open scoped ContDiff
variable (b c e : ℝ) (k : Matrix3) (v : ℝ)

def unitMetric : Matrix3 := fun a d => if a = d then 1 else 0

theorem christAt (n : I → ℝ) (t : ℝ) (a i j : I) :
    christ unitMetric (t • (firstJet k v n).1) a i j = t * conn k n a i j := by
  simp [christ,unitMetric,lower,firstJet,conn,ite_mul]
  ring

theorem christDAt (n : I → ℝ) (H : Matrix3) (t : ℝ) (l a i j : I) :
    christD unitMetric (t • (firstJet k v n).1) (t • (secondJet k v H).1) l a i j =
      dConn k n H t l a i j := by
  have h : (t • (secondJet k v H).1) l = t • (firstJet k v (H l)).1 := rfl
  rw [christD,h,christAt k v,dConn,sub_eq_add_neg,← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  simp [inverseD,unitMetric,lower,firstJet,conn,ite_mul,mul_ite]
  ring

theorem normalPath (u n : I → ℝ) (H : Matrix3) (t : ℝ) :
    potential b c e unitMetric ((0,u) + t • firstJet k v n,t • secondJet k v H) =
      density b c e k v u n H t := by
  let G := t • (firstJet k v n).1
  let E := t • (secondJet k v H).1
  have rc : ∑ i, curv unitMetric G E i i = ricci k n H t := by
    simp only [G,E,curv,ricci,christDAt k v,christAt k v]
  have id (F : I → I → ℝ) : (∑ i, ∑ j, unitMetric i j * F i j) = ∑ i, F i i := by
    simp [unitMetric,ite_mul]
  rw [potential,id,density,← rc]
  simp only [lap,square,Finset.mul_sum,← Finset.sum_sub_distrib,Prod.fst_add,
    Prod.snd_add,Prod.smul_fst,Prod.smul_snd,zero_add,christAt k v]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [firstJet,secondJet,Pi.smul_apply,Pi.add_apply,smul_eq_mul,G,E]
  simp only [← mul_assoc,pow_two]

theorem backgroundPath (u n : I → ℝ) (H : Matrix3) (s : Second) (t : ℝ) :
    potential b c e unitMetric (((0,u),s) + t • (firstJet k v n,secondJet k v H)) =
      density b c e k v u n H t + leading b e unitMetric s := by
  have h := principalChange b c e unitMetric
    ((0,u) + t • firstJet k v n,t • secondJet k v H) s 1
  rw [normalPath,one_smul,one_mul,add_comm (t • secondJet k v H)] at h
  exact h

end Gravity.ClockKinetic.Jet
