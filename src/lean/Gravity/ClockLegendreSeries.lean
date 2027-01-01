module
public import Gravity.ClockLegendreParity
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Radial derivatives determine the analytic germ. No velocity
series or convergence radius needs to be supplied. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion
open ClockKinetic Filter Topology Set
open scoped ContDiff

def radial (n : ℕ) (f : X → ℝ) (v : X) :=
  iteratedDeriv n (fun t : ℝ => f (t • v)) 0

theorem diagonal {f : X → ℝ} (a : AnalyticAt ℝ f 0) (n : ℕ) (v : X) :
    radial n f v = iteratedFDeriv ℝ n f 0 (fun _ => v) := by
  let g := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  obtain ⟨s,sub,op,h⟩ := mem_nhds_iff.mp a.eventually_analyticAt
  have hx : g 0 ∈ s := by simpa using h
  have d : ContDiffOn ℝ n f s := fun x m => (sub m : AnalyticAt ℝ f x).contDiffAt.contDiffWithinAt
  have t := op.preimage g.continuous
  have af : ContDiffAt ℝ n f (g 0) := by simpa using (a.contDiffAt (n := n))
  have k := g.iteratedFDerivWithin_comp_right d op.uniqueDiffOn t.uniqueDiffOn hx
    (i := n) le_rfl
  rw [iteratedFDerivWithin_eq_iteratedFDeriv t.uniqueDiffOn (af.comp 0 g.contDiff.contDiffAt) hx,
    iteratedFDerivWithin_eq_iteratedFDeriv op.uniqueDiffOn af hx] at k
  change iteratedDeriv n (f ∘ g) 0 = _
  rw [iteratedDeriv_eq_iteratedFDeriv,k]
  simp [g,ContinuousMultilinearMap.compContinuousLinearMap_apply]

theorem radialSum {f : X → ℝ} (a : AnalyticAt ℝ f 0) :
    ∀ᶠ v in 𝓝 (0:X), HasSum (fun n => (n.factorial : ℝ)⁻¹ * radial n f v) (f v) := by
  obtain ⟨p,r,h⟩ := a
  filter_upwards [Metric.eball_mem_nhds (0:X) h.r_pos] with v hv
  have e : AnalyticAt ℝ f 0 := ⟨p,r,h⟩
  simpa only [diagonal e,smul_eq_mul,zero_add] using h.hasSum_iteratedFDeriv (y := v) hv

theorem determined {f g : X → ℝ} (a : AnalyticAt ℝ f 0) (b : AnalyticAt ℝ g 0)
    (flat : ∀ n v, radial n (f - g) v = 0) : f =ᶠ[𝓝 0] g := by
  filter_upwards [radialSum (a.sub b)] with v hv
  apply sub_eq_zero.mp
  apply hv.unique
  simp only [flat,mul_zero]
  exact hasSum_zero

theorem evenRadial {f : X → ℝ} (even : ∀ᶠ x in 𝓝 (0:X), f (-x) = f x) (n : ℕ) (v : X) :
    radial n f (-v) = radial n f v := by
  have t : Tendsto (fun r : ℝ => r • v) (𝓝 0) (𝓝 0) := by
    simpa using! (continuous_id.smul continuous_const : Continuous (fun r : ℝ => r • v)).tendsto 0
  apply EventuallyEq.iteratedDeriv_eq
  filter_upwards [t.eventually even] with r h
  simpa only [smul_neg] using h

theorem radialOrigin (f : X → ℝ) (n : ℕ) : radial (n+1) f 0 = 0 := by
  simp [radial,iteratedDeriv_succ']

end Gravity.ClockRecursion
