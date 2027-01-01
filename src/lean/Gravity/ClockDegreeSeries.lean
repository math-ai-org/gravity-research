module
public import Gravity.ClockDegreeKernel

/-! Identify the coefficients extracted from the weak identity with
the analytic radial derivatives of the two Legendre transforms. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
variable {H G : B → X → ℝ} {W : Set (B × X)} {b : Patch → B}
variable [FiniteDimensional ℝ B] {z : B} (a : Regular H z) (d : Regular G z)

include a d in
theorem regularDifference (v : X) (k : ℕ) :
    ContDiffAt ℝ ∞ (slice (difference H G) k) (z,v) :=
  sliceSmooth ((smoothScaled a v).sub (smoothScaled d v)) k

include a d in
theorem coefficient (v : X) (k : ℕ) :
    slice (difference H G) k (z,v) =
      radial k (lagrangian (H z) - lagrangian (G z)) v :=
  stageEq ((smoothScaled a v).sub (smoothScaled d v)) k

include a d in
theorem parity (v : X) (k : ℕ) :
    slice (difference H G) k (z,-v) = slice (difference H G) k (z,v) := by
  rw [coefficient a d,coefficient a d]
  apply evenRadial
  filter_upwards [evenLegendre a.analytic a.even a.hessian,
    evenLegendre d.analytic d.even d.hessian] with y u w
  simp only [Pi.sub_apply,u,w]

include a d in
theorem coefficientZero (same : H z 0 = G z 0) (v : X) :
    slice (difference H G) 0 (z,v) = 0 := by
  rw [coefficient a d]
  simp [radial,(legendre a.analytic a.even a.hessian).2.1,
    (legendre d.analytic d.even d.hessian).2.1,same]

include a d in
theorem equality {U : Set X} (con : IsPreconnected U) (hz : 0 ∈ U)
    (h : AnalyticOnNhd ℝ (H z) U) (g : AnalyticOnNhd ℝ (G z) U)
    (vanish : ∀ k v, slice (difference H G) k (z,v) = 0) :
    EqOn (H z) (G z) U := by
  apply dualUnique a.analytic a.even a.hessian con hz h g d.even d.hessian
  apply determined (legendre a.analytic a.even a.hessian).1 (legendre d.analytic d.even d.hessian).1
  exact fun k v => (coefficient a d v k).symm.trans (vanish k v)

end Gravity.ClockRecursion
