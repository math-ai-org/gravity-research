module
public import Gravity.TorusCurvature

/-! Contract the cyclic curvature identity in the two different
index pairs. All contractions use the densitized metric. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusContraction
open TorusCoordinates (Mat)
open TorusPivot (Symmetric)
open TorusConnection
open HarmonicJets (Index)
open scoped Matrix

abbrev Curvature := Index → Index → Mat
abbrev Derivative := Index → Curvature

def Skew (M : Mat) (R : Curvature) := ∀ i j a b, (R i j * M) a b = -(R i j * M) b a
def Anti (R : Curvature) := ∀ i j, R i j = -R j i
def Cyclic (P : Derivative) := ∀ i j k, P i j k + P j k i + P k i j = 0

def ric (R : Curvature) : Mat := Matrix.of fun i j => ∑ a, R a i a j
def left (M : Mat) (P : Derivative) (k : Index) := ∑ i, ∑ a, (P i a k * M) a i
def right (M : Mat) (P : Derivative) (k : Index) := ∑ i, ∑ a, (P k a i * M) a i

variable {M : Mat} {R : Curvature} {P : Derivative} {A : Tensor}

theorem cyclic (s : ∀ i, Skew M (P i)) (a : ∀ i, Anti (P i)) (c : Cyclic P) (k : Index) :
    2 * left M P k = right M P k := by
  have e (i j : Index) :
      (P i j k * M) j i + (P j i k * M) i j = (P k j i * M) j i := by
    have h := congrArg (fun X : Mat => (X * M) j i) (c i j k)
    simp only [add_mul,Matrix.add_apply,zero_mul,Matrix.zero_apply] at h
    rw [a j k i,a k i j,neg_mul,neg_mul,Matrix.neg_apply,Matrix.neg_apply,s j i k j i] at h
    exact by linarith
  unfold left right
  rw [two_mul]
  conv_lhs => rhs; rw [Finset.sum_comm]
  simp only [← Finset.sum_add_distrib,e]

theorem skewZero (s : Skew M R) (t : TorsionFree A) (k : Index) :
    (∑ i, ∑ a, (A i * R a k * M) a i) = 0 := by
  have f (i a : Index) : (A i * R a k * M) a i =
      ∑ b, A i a b * (R a k * M) b i := by rw [mul_assoc,Matrix.mul_apply]
  simp only [f]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun a _ => ?_
  have e : (∑ i, ∑ b, A i a b * (R a k * M) b i) =
      -(∑ i, ∑ b, A i a b * (R a k * M) b i) := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ =>
      by rw [t b a i,s a k i b,mul_neg]
  linarith

theorem sumRic (R : Curvature) (Y : Tensor) (k : Index) :
    (∑ i, ∑ a, (R a k * Y i) a i) = ∑ b, (∑ i, Y i b i) * ric R k b := by
  simp only [ric,Matrix.of_apply,Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]; enter [2,i]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => mul_comm _ _


theorem product (s : Skew M R) (r : Anti R) (B : Mat) :
    (∑ i, ∑ a, (B * R a i * M) a i) = ∑ a, ∑ b, B a b * (ric R * M) a b := by
  have e (i a : Index) : (B * R a i * M) a i = ∑ b, B a b * (R i a * M) i b := by
    rw [mul_assoc,Matrix.mul_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [s a i b i,r a i,neg_mul,Matrix.neg_apply,neg_neg]
  simp only [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [ric,Matrix.mul_apply,Matrix.of_apply,Finset.sum_mul,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]

theorem productRight (m : Symmetric M) (v : Symmetric (ric R)) (B : Mat) :
    (∑ i, ∑ a, (R a i * B * M) a i) = ∑ a, ∑ b, B a b * (ric R * M) a b := by
  have e (i : Index) : (∑ a, (R a i * B * M) a i) =
      ∑ b, ric R i b * (B * M) b i := by
    simp only [mul_assoc,ric,Matrix.of_apply,Finset.sum_mul]
    rw [Finset.sum_comm]
    rfl
  simp only [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Matrix.mul_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ =>
    by rw [v i a,m b i]; ring

def covariant (A : Tensor) (R : Curvature) (T : Derivative) (i j k : Index) :=
  T i j k + A i * R j k - R j k * A i

theorem leftCovariant (s : Skew M R) (t : TorsionFree A) (T : Derivative) (k : Index) :
    left M (covariant A R T) k = left M T k - ∑ b, contracted M A b * ric R k b := by
  simp only [left,covariant,sub_mul,add_mul,Matrix.sub_apply,Matrix.add_apply,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,skewZero s t,add_zero]
  have e := sumRic R (fun i => A i * M) k
  simp only [← mul_assoc] at e
  rw [e]
  rfl

theorem rightCovariant (s : Skew M R) (r : Anti R) (m : Symmetric M) (v : Symmetric (ric R))
    (A : Tensor) (T : Derivative) (k : Index) :
    right M (covariant A R T) k = right M T k := by
  simp only [right,covariant,sub_mul,add_mul,Matrix.sub_apply,Matrix.add_apply,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,product s r,productRight m v,add_sub_cancel_right]

theorem leftRicci (m : Symmetric M) (T : Derivative) (k : Index) :
    left M T k = ∑ i, ∑ j, M i j * ric (T i) k j := by
  simp only [left,ric,Matrix.mul_apply,Matrix.of_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => by rw [m j i,mul_comm]

theorem rightRicci (m : Symmetric M) (T : Derivative) (k : Index) :
    right M T k = ∑ i, ∑ j, M i j * ric (T k) i j := by
  simp only [right,ric,Matrix.mul_apply,Matrix.of_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => by rw [m j i,mul_comm]
end Gravity.TorusContraction
