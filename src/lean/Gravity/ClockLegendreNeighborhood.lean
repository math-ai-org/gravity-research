module
public import Gravity.ClockLegendreDifferential

/-! On an open smooth Hamiltonian chart the inverse is smooth in a
neighbourhood of the resting section, including nonzero velocities. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion
open ClockKinetic Filter Topology Set
open scoped ContDiff
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  {H : B → X → ℝ} {z : B}

omit [FiniteDimensional ℝ B] in
theorem recoverZero (a : Regular H z) : recoverMap H (z,0) = (z,0) :=
  Prod.ext rfl (localBranch a.analytic a.even a.hessian).2.1

theorem smoothBranchNear (a : Regular H z)
    (h : ∀ᶠ p in 𝓝 (z,(0:X)), ContDiffAt ℝ ∞ (Function.uncurry H) p) :
    ∀ᶠ p in 𝓝 (z,(0:X)), ContDiffAt ℝ ∞ (recoverMap H) p := by
  obtain ⟨D,d⟩ := velocityInvertible a
  have reg := smoothVelocity a
  let E := reg.toOpenPartialHomeomorph _ d (by simp)
  have src : (z,(0:X)) ∈ E.source := reg.mem_toOpenPartialHomeomorph_source d (by simp)
  have fix : E (z,0) = (z,0) := rest a
  have tgt : (z,(0:X)) ∈ E.target := fix ▸ E.map_source src
  obtain ⟨i,r⟩ := parameterInverse a
  have near : Tendsto (recoverMap H) (𝓝 (z,0)) (𝓝 (z,0)) := by
    simpa only [recoverZero a] using i.continuousAt.tendsto
  have eq : recoverMap H =ᶠ[𝓝 (z,(0:X))] E.symm := by
    filter_upwards [r,near.eventually (E.open_source.eventually_mem src)] with p hp sp
    have k : E (recoverMap H p) = p := Prod.ext rfl hp
    exact (E.left_inv sp).symm.trans (congrArg E.symm k)
  have t : Tendsto E.symm (𝓝 (z,0)) (𝓝 (z,0)) := near.congr' eq
  have inv : (fderiv ℝ (velocityMap H) (z,0)).IsInvertible := ⟨D,d.fderiv.symm⟩
  have v := (reg.continuousAt_fderiv (by simp)).eventually inv.eventually_nhds
  filter_upwards [eq.eventuallyEq_nhds,E.open_target.eventually_mem tgt,t.eventually h,t.eventually v]
    with y hy ty ay iy
  obtain ⟨A,g⟩ := iy
  have s : ContDiffAt ℝ ∞ (velocityMap H) (E.symm y) := velocityRegular ay
  have b : HasFDerivAt (velocityMap H) A.toContinuousLinearMap (E.symm y) := by
    rw [g]
    exact (s.differentiableAt (by simp)).hasFDerivAt
  exact (E.contDiffAt_symm ty b s).congr_of_eventuallyEq hy

end Gravity.ClockRecursion
