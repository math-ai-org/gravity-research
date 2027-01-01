module
public import Gravity.ClockNormalBasis

/-! Frame contractions of a gradient, a two-tensor and a connection
derivative. The output index of the last tensor uses the dual coframe. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff
open Jet (smooth adjoint partialGrad partialHess evaluate Triple Second)

namespace Potential
open Jet (Spatial firstJet secondJet hessianJet gradientJet)
namespace Normal
open Jet (Triple Quad)
variable {u : X} {p : Site}

def scalar (D : Quad) := ∑ a, ∑ i, (D a a i i - D i a i a)

def outer (v : I → ℝ) : Matrix3 := fun i j => v i * v j

def sumDiag (S : Matrix3) := ∑ i, S i i

namespace Basis
variable (r : Basis u)

def vector (v : I → ℝ) (i : I) := ∑ a, r.P a i * v a
def two (S : Matrix3) (i j : I) := ∑ a, r.P a i * ∑ b, r.P b j * S a b

def four (D : Quad) (k a i j : I) :=
  ∑ l, r.P l k * ∑ b, r.Q a b * ∑ m, r.P m i * ∑ n, r.P n j * D l b m n

theorem square (v : I → ℝ) : outer (r.vector v) = r.two (outer v) := by
  funext i j
  simp only [outer,vector,two,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem diagonal (S : Matrix3) : sumDiag (r.two S) = tr (upper u) S := by
  simp only [sumDiag,two,tr,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,r.pair]

theorem alternate (D : Quad) (k a i j : I) :
    r.four D k a i j - r.four D j a i k =
      r.four (fun l b m n => D l b m n - D n b m l) k a i j := by
  simp only [four,Finset.mul_sum,mul_sub,Finset.sum_sub_distrib,← mul_assoc]
  congr 1
  conv_rhs =>
    arg 2; ext l
    rw [Finset.sum_comm]
    arg 2; ext m
    rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext n
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_rhs =>
    rw [Finset.sum_comm]
    arg 2; ext m
    rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem firstPair (D : Quad) (i : I) :
    ∑ a, r.four D a a i i = r.two (fun m n => ∑ a, D a a m n) i i := by
  unfold four
  rw [Finset.sum_comm]
  have h (l : I) : (∑ a, r.P l a * ∑ b, r.Q a b *
      ∑ m, r.P m i * ∑ n, r.P n i * D l b m n) =
      ∑ m, r.P m i * ∑ n, r.P n i * D l l m n := by
    let F := fun b => ∑ m, r.P m i * ∑ n, r.P n i * D l b m n
    change (∑ a, r.P l a * ∑ b, r.Q a b * F b) = F l
    simp only [Finset.mul_sum,← mul_assoc]
    rw [Finset.sum_comm]
    simp [← Finset.sum_mul,r.dual,ite_mul]
  simp_rw [h]
  simp only [two,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem contraction (D : Quad) :
    scalar (r.four D) = tr (upper u) (fun i j => ∑ a, (D a a i j - D j a i a)) := by
  unfold scalar
  simp_rw [r.alternate]
  rw [Finset.sum_comm]
  simp_rw [r.firstPair]
  exact r.diagonal _

end Basis

end Normal
end Potential
end Gravity.ClockRecursion
