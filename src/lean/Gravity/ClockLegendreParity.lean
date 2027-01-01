module
public import Gravity.ClockLegendreDual

/-! Parity descends through the same inverse branch. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion
open ClockKinetic Filter Topology Set
open scoped ContDiff
variable {H : X → ℝ}
  (h : AnalyticAt ℝ H 0) (even : ∀ᶠ x in 𝓝 (0:X), H (-x) = H x)
  (nd : Function.Injective (fderiv ℝ (fderiv ℝ H) 0))

include h even in
theorem oddGradient : ∀ᶠ y in 𝓝 (0:X), momentum H (-y) = -momentum H y := by
  have s : Tendsto (fun x : X => -x) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0:X))
  have g : (fun y => H (-y)) =ᶠ[𝓝 0] H := even
  filter_upwards [g.fderiv (𝕜 := ℝ),s.eventually h.eventually_analyticAt] with y d a
  have left := a.differentiableAt.hasFDerivAt.comp y (hasFDerivAt_id (𝕜 := ℝ) y).neg
  have k : fderiv ℝ H y = _ := d.symm.trans left.fderiv
  funext i
  simp [momentum,k]

include h even nd in
theorem evenLegendre : ∀ᶠ v in 𝓝 (0:X), lagrangian H (-v) = lagrangian H v := by
  obtain ⟨p,z,r,l⟩ := localBranch h even nd
  have t : Tendsto (inverse H) (𝓝 0) (𝓝 0) := by simpa only [z] using p.continuousAt.tendsto
  have neg : Tendsto (fun x : X => -x) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0:X))
  filter_upwards [r,t.eventually even,t.eventually (oddGradient h even),
    t.eventually (neg.eventually l)] with v a u o b
  rw [o,a] at b
  simp [lagrangian,b,u]

include h even nd in
theorem dualUnique {G : X → ℝ} {U : Set X}
    (con : IsPreconnected U) (hz : 0 ∈ U) (ha : AnalyticOnNhd ℝ H U) (ga : AnalyticOnNhd ℝ G U)
    (ev : ∀ᶠ x in 𝓝 (0:X), G (-x) = G x)
    (gd : Function.Injective (fderiv ℝ (fderiv ℝ G) 0))
    (eq : lagrangian H =ᶠ[𝓝 0] lagrangian G) : Set.EqOn H G U := by
  obtain ⟨_,_,lh,_,right⟩ := legendre h even nd
  have near : Tendsto (momentum H) (𝓝 0) (𝓝 0) := by
    simpa only [gradientZero h even] using (analyticGradient h).continuousAt.tendsto
  exact recover con hz ha ga lh (legendre (ga 0 hz) ev gd).2.2.1 _ near right eq

end Gravity.ClockRecursion
