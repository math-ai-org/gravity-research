module
public import Gravity.ClockSmear

/-! Lapse-dependent parts of the metric and scalar gradients in an
orthonormal frame. Arbitrary terms proportional to the undifferentiated
lapse are retained in the canonical pairing. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockKinetic
open MeasureTheory Filter Topology Set
open scoped ContDiff

abbrev Matrix3 := I → I → ℝ

def trace (h : Matrix3) := ∑ i, h i i
def dot (u v : I → ℝ) := ∑ i, u i * v i

def metricGrad (b e : ℝ) (u n : I → ℝ) (H : Matrix3) (k l : I) :=
  -b * (H k l - if k = l then trace H else 0) +
    e/2 * ((if k = l then dot n u else 0) - n k*u l - n l*u k)

def scalarGrad (c e : ℝ) (u n : I → ℝ) (H : Matrix3) :=
  -e * trace H + 2*c*dot n u

def force (f : X → ℝ) (b c e : ℝ) (x : X) (u n : I → ℝ) (H : Matrix3) :=
  (∑ k, ∑ l, 2*K f k l x * metricGrad b e u n H k l) + V f x * scalarGrad c e u n H

def firstOrder (f : X → ℝ) (c e : ℝ) (x : X) (u : I → ℝ) (k : I) :=
  e*(trK f x*u k - 2*∑ l, K f k l x*u l) + 2*c*V f x*u k

theorem forceFormula (f : X → ℝ) (b c e : ℝ) (x : X) (u n : I → ℝ) (H : Matrix3) :
    force f b c e x u n H =
      (∑ k, firstOrder f c e x u k * n k) - ∑ k, ∑ l, R f b e k l x * H k l := by
  norm_num [force,metricGrad,scalarGrad,trace,dot,firstOrder,trK,R,Fin.sum_univ_three,K,slot]
  ring

theorem swapR (f : X → ℝ) (b e : ℝ) (x : X) (i j : I) : R f b e i j x = R f b e j i x := by
  simp only [R,K,swap i j,eq_comm (a := i) (b := j)]

namespace Chart
variable (q : Chart)

def gradient (N : Patch → ℝ) (x : Patch) (k : I) :=
  ∑ i, q.frame i k x * partialD i N x

def covariant (N : Patch → ℝ) (x : Patch) (i j : I) :=
  partialD j (partialD i N) x - ∑ k, q.gamma k i j x * partialD k N x

def hessian (N : Patch → ℝ) (x : Patch) (k l : I) :=
  ∑ i, ∑ j, q.frame i k x * q.frame j l x * q.covariant N x i j

def cotangent (f : X → ℝ) (b c e : ℝ) (Z N : Patch → ℝ) (x : Patch) :=
  Z x * N x + q.density x *
    force f b c e (q.mom x) (q.grad x) (q.gradient N x) (q.hessian N x)

theorem symFlux (f : X → ℝ) (b e : ℝ) (x : Patch) (i j : I) :
    q.flux f b e i j x = q.flux f b e j i x := by
  unfold flux
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
    by rw [swapR f b e _ l k,mul_comm (q.frame i l x)]

theorem pushHessian (f : X → ℝ) (b e : ℝ) (N : Patch → ℝ) (x : Patch) :
    q.density x * (∑ k, ∑ l, R f b e k l (q.mom x) * q.hessian N x k l) =
      ∑ i, ∑ j, q.flux f b e i j x * q.covariant N x i j := by
  simp only [hessian,flux,Finset.mul_sum,Finset.sum_mul]
  rw [← Fintype.sum_prod_type',← Fintype.sum_prod_type' (f := fun i j =>
    ∑ k, ∑ l, q.density x * (q.frame i k x * q.frame j l x * R f b e k l (q.mom x)) *
      q.covariant N x i j)]
  simp_rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Equiv.prodComm (I × I) (I × I)) _ _ fun _ => ?_
  simp [Equiv.prodComm_apply]
  ring

theorem pushGradient (F : I → ℝ) (N : Patch → ℝ) (x : Patch) :
    q.density x * (∑ k, F k * q.gradient N x k) =
      ∑ i, q.density x * (∑ k, q.frame i k x * F k) * partialD i N x := by
  simp only [gradient,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem gammaTerm (A : I → I → ℝ) (u : I → ℝ) (x : Patch) :
    (∑ i, ∑ j, A i j * ∑ k, q.gamma k i j x * u k) =
      ∑ k, (∑ i, ∑ j, q.gamma k i j x * A i j) * u k := by
  simp only [Finset.mul_sum,Finset.sum_mul]
  conv_lhs =>
    arg 2
    ext
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

theorem lower (f : X → ℝ) (b c e : ℝ) (Z N : Patch → ℝ) (x : Patch) :
    q.cotangent f b c e Z N x =
      rate (q.flux f b e) (q.drift f b c e) Z N x := by
  rw [cotangent,forceFormula,mul_sub,pushGradient,pushHessian]
  simp only [covariant,rate,drift,firstOrder,mul_sub,add_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw [q.gammaTerm (fun i j => q.flux f b e i j x) (fun k => partialD k N x)]
  abel

end Chart
end Gravity.ClockKinetic
