module
public import Gravity.ClockDegreeUniqueness
public import Gravity.ClockCurvedTranspose

/-! The adjoint of a variable-coefficient second-order operator.
In the two-lapse combination the derivatives of its leading coefficient
survive, including derivatives of the scalar curvature coupling. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff
open Jet (smooth adjoint partialGrad partialHess evaluate)
variable {L : I → Patch → ℝ} {Q : I → I → Patch → ℝ} {N M : Patch → ℝ}

def traceDrift (L : I → Patch → ℝ) (Q : I → I → Patch → ℝ) (i : I) (x : Patch) :=
  2 * (∑ j, partialD j (Q i j) x) - L i x

theorem transposePoint (l : ∀ i, smooth (L i)) (q : ∀ i j, smooth (Q i j))
    (s : ∀ i j, Q i j = Q j i) (n : smooth N) (x : Patch) :
    adjoint L Q N x =
      -rate Q (fun i y => -traceDrift L Q i y) (fun y => -adjoint L Q 1 y) N x := by
  have swap :
      (∑ i, ∑ j, partialD i (Q i j) x * partialD j N x) =
        ∑ i, ∑ j, partialD j (Q i j) x * partialD i N x := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [s j i]
  have a (i j : I) :
      partialD j (partialD i (Q i j * N)) x =
      Q i j x * partialD j (partialD i N) x + partialD j (Q i j) x * partialD i N x +
      partialD j (partialD i (Q i j)) x * N x + partialD i (Q i j) x * partialD j N x := by
    rw [Jet.second (q i j) n]
    ring
  have b (i : I) : partialD i (L i * N) x =
      L i x * partialD i N x + partialD i (L i) x * N x := by
    rw [Jet.product (l i) n]
    ring
  simp only [rate,traceDrift,adjoint,a,b,mul_one,neg_mul,sub_mul,Finset.sum_mul,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_neg_distrib,swap]
  simp only [mul_assoc,← Finset.mul_sum]
  simp only [← Finset.sum_mul]
  ring

def transport (L : I → Patch → ℝ) (Q : I → I → Patch → ℝ) (W : I → Patch → ℝ) (x : Patch) :=
  ∑ i, ((∑ j, Q i j x * partialD j (W i) x) + traceDrift L Q i x * W i x)

theorem antisymmetric (l : ∀ i, smooth (L i)) (q : ∀ i j, smooth (Q i j))
    (s : ∀ i j, Q i j = Q j i) (n : test univ N) (m : test univ M) (x : Patch) :
    N x * adjoint L Q M x - M x * adjoint L Q N x = transport L Q (Y N M) x := by
  rw [transposePoint l q s m.1,transposePoint l q s n.1]
  have e := rateFormula (A := Q) (B := fun i y => -traceDrift L Q i y)
    (fun y => -adjoint L Q 1 y) n m x (fun i j => congrFun (s i j) x)
  simp only [neg_mul,sub_neg_eq_add] at e
  unfold transport
  rw [← e]
  ring

end Gravity.ClockRecursion
