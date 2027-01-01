module
public import Gravity.ClockPotentialRecursion

/-! Sum the analytic velocity series on the local inverse branch. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff
open Jet (smooth adjoint partialGrad partialHess evaluate Triple Second)

namespace Potential
open Jet (Spatial firstJet secondJet hessianJet gradientJet)
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {π : B →L[ℝ] Site} {C : Coefficients} {H : B → X → ℝ} {q : SectionData B}
variable [FiniteDimensional ℝ B] {Ω : Set B}

namespace chartRange
variable (r : chartRange π C H Ω) (op : IsOpen Ω) {z : B}
include r op

theorem localFormula (hz : z ∈ Ω) :
    ∀ᶠ v in 𝓝 (0:X), lagrangian (H z) v = C.energy (π z) + C.kinetic (π z).1 v := by
  have h := r.regular hz
  have l := legendre h.analytic h.even h.hessian
  filter_upwards [radialSum l.1] with v hv
  have d (k : ℕ) : slice (scaled H) k (z,v) = radial k (lagrangian (H z)) v :=
    stageEq (smoothScaled h v) k
  have a : radial 0 (lagrangian (H z)) v = C.energy (π z) := by
    simp [radial,l.2.1,r.rest hz]
  have b : radial 2 (lagrangian (H z)) v / 2 = C.kinetic (π z).1 v :=
    (congrArg (· / 2) (d 2).symm).trans (r.secondOrder op hz v)
  rw [← hv.tsum_eq,tsum_eq_sum (s := {0,2})]
  · rw [Finset.sum_insert (by simp),Finset.sum_singleton,a,← b]
    norm_num [Nat.factorial]
    ring
  intro k hk
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk
  rw [← d,r.truncates op k hk.1 hk.2 z hz v,mul_zero]

end chartRange
end Potential
end Gravity.ClockRecursion
