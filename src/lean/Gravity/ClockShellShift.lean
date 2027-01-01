module
public import Gravity.ClockShellFlux

/-! Cancellation of the spatial bracket on the constraint surface. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockKinetic.Chart
open MeasureTheory Set Filter Topology
open scoped ContDiff Matrix Matrix.Norms.Operator
variable {q : Chart} {g : Metric} {φ : Patch → ℝ} {x : Patch} {f : X → ℝ}
  {Ω : Set X} {b c e U A Z : ℝ} {N M : Patch → ℝ}

theorem swapTensor (q : Chart) (i j : I) (x : Patch) : q.tensor i j x = q.tensor j i x := by
  unfold tensor
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
    by rw [swap l k,mul_comm (q.frame i l x)]

theorem weightedDivergence (hx : x ∈ q.patch) (d : q.analytic g φ x)
    (a : ∀ y ∈ q.patch, q.geometric g φ y) (i : I) :
    (∑ j, partialD j q.density x * q.tensor i j x) =
      q.density x * ∑ j, ∑ k, q.gamma j j k x * q.tensor i k x := by
  simp only [densityDerivative hx d a,← mul_assoc,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]

theorem currentIdentity (hx : x ∈ q.patch) (d : q.analytic g φ x)
    (a : ∀ y ∈ q.patch, q.geometric g φ y) (n : test q.patch N) (m : test q.patch M)
    (r : ∀ i, 2*q.div x i = q.mom x 6*q.raised φ x i) :
    q.spatial φ (Y N M) x = 2 * ∑ i, ∑ j, partialD j (q.current N M i j) x := by
  have k (i : I) :
      ∑ j, partialD j (q.current N M i j) x =
        q.density x * ((∑ j, q.tensor i j x * partialD j (Y N M i) x) +
          (q.div x i - ∑ j, ∑ l, q.gamma i j l x * q.tensor j l x) * Y N M i x) := by
    have t : (∑ j, ∑ l, q.gamma i j l x * q.tensor j l x) =
        ∑ j, ∑ l, q.gamma i j l x * q.tensor l j x :=
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by rw [swapTensor q j l]
    simp only [currentRate d n m,Finset.sum_add_distrib,← Finset.sum_mul,
      weightedDivergence hx d a,t,div]
    simp only [mul_assoc,← Finset.mul_sum]
    ring
  simp only [spatial,k,mul_sub,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    sub_mul]
  rw [q.gammaTerm (fun i j => q.tensor i j x) (fun k => Y N M k x)]
  have u : q.mom x 6 * ∑ i, q.raised φ x i * Y N M i x =
      2 * ∑ i, q.div x i * Y N M i x := by
    simp only [Finset.mul_sum,← mul_assoc,r]
  rw [u]
  ring

end Gravity.ClockKinetic.Chart
