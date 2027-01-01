module
public import Gravity.ClockLegendreBranch

/-! The Legendre identity and both gradient identities near rest. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion
open ClockKinetic Filter Topology Set
open scoped ContDiff
variable {H : X → ℝ}

theorem linearPair (p : X → X) {v : X} (d : DifferentiableAt ℝ p v) (w : X) :
    HasDerivAt (fun t : ℝ => ∑ i, p (v + t • w) i * (v + t • w) i)
      (∑ i, (fderiv ℝ p v w i * v i + p v i * w i)) 0 := by
  have u : HasDerivAt (fun t : ℝ => v + t • w) w 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add v
  have z : HasDerivAt (fun t : ℝ => p (v + t • w)) (fderiv ℝ p v w) 0 :=
    d.hasFDerivAt.comp_hasDerivAt_of_eq 0 u (by simp)
  apply HasDerivAt.fun_sum
  intro i _
  simpa using (hasDerivAt_pi.mp z i).fun_mul (hasDerivAt_pi.mp u i)

theorem analyticLegendre {v : X} (p : AnalyticAt ℝ (inverse H) v)
    (h : AnalyticAt ℝ H (inverse H v)) : AnalyticAt ℝ (lagrangian H) v := by
  apply AnalyticAt.sub _ (h.comp p)
  refine Finset.analyticAt_fun_sum _ fun i _ => ?_
  exact (((ContinuousLinearMap.proj i : X →L[ℝ] ℝ).analyticAt _).comp p).mul
    ((ContinuousLinearMap.proj i : X →L[ℝ] ℝ).analyticAt _)

theorem conjugate {v : X} (p : AnalyticAt ℝ (inverse H) v)
    (h : AnalyticAt ℝ H (inverse H v)) (eq : momentum H (inverse H v) = v) :
    momentum (lagrangian H) v = inverse H v := by
  funext i
  let y := inverse H v
  let w := axis i
  let B := fderiv ℝ (inverse H) v w
  have d : HasDerivAt (fun t : ℝ => inverse H (v + t • w)) B 0 :=
    p.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
      (by simpa using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add v) (by simp)
  have e : HasDerivAt (fun t : ℝ => H (inverse H (v + t • w)))
      (fderiv ℝ H y B) 0 :=
    h.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 d (by simp)
  have l := (linearPair _ p.differentiableAt w).fun_sub e
  have r := (analyticLegendre p h).differentiableAt.hasFDerivAt.hasLineDerivAt w
  change fderiv ℝ (lagrangian H) v w = _
  rw [r.unique l,pairing (fderiv ℝ H y)]
  change (∑ j, (B j * v j + y j * w j)) - (∑ j, momentum H y j * B j) = y i
  change momentum H y = v at eq
  simp [eq,Finset.sum_add_distrib,mul_comm,w,axis,Pi.single_apply]

def Legendre (H : X → ℝ) :=
  AnalyticAt ℝ (lagrangian H) 0 ∧ lagrangian H 0 = -H 0 ∧
  dual (lagrangian H) H ∧
  (∀ᶠ v in 𝓝 0, momentum (lagrangian H) v = inverse H v) ∧
  (∀ᶠ y in 𝓝 0, momentum (lagrangian H) (momentum H y) = y)

theorem legendre (h : AnalyticAt ℝ H 0) (even : ∀ᶠ x in 𝓝 (0:X), H (-x) = H x)
    (nd : Function.Injective (fderiv ℝ (fderiv ℝ H) 0)) : Legendre H := by
  obtain ⟨p,z,r,l⟩ := localBranch h even nd
  have t : Tendsto (inverse H) (𝓝 0) (𝓝 0) := by simpa only [z] using p.continuousAt.tendsto
  have m : Tendsto (momentum H) (𝓝 0) (𝓝 0) := by
    simpa only [gradientZero h even] using (analyticGradient h).continuousAt.tendsto
  have e : ∀ᶠ v in 𝓝 0, momentum (lagrangian H) v = inverse H v := by
    filter_upwards [r,p.eventually_analyticAt,t.eventually h.eventually_analyticAt] with v a b c
    exact conjugate b c a
  refine ⟨analyticLegendre p (by rwa [z]),by simp [lagrangian,z],?_,e,?_⟩
  · filter_upwards [e] with v hv
    rw [hv,lagrangian]
    ring
  filter_upwards [m.eventually e,l] with y hy ly
  rw [hy,ly]

end Gravity.ClockRecursion
