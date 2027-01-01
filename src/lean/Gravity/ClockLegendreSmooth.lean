module
public import Gravity.ClockLegendreParameter

/-! Joint smoothness of the chosen branch and the density, locally
uniform in the spatial parameters. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion
open ClockKinetic Filter Topology Set
open scoped ContDiff
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  {H : B → X → ℝ} {z : B}

omit [FiniteDimensional ℝ B] in
theorem rest (a : Regular H z) : velocityMap H (z,0) = (z,0) :=
  Prod.ext rfl (gradientZero a.analytic a.even)

theorem parameterInverse (a : Regular H z) :
    ContDiffAt ℝ ∞ (recoverMap H) (z,0) ∧
    (∀ᶠ p in 𝓝 (z,(0:X)), momentum (H p.1) (inverse (H p.1) p.2) = p.2) := by
  obtain ⟨D,d⟩ := velocityInvertible a
  have reg := smoothVelocity a
  let E := reg.toOpenPartialHomeomorph _ d (by simp)
  have src : (z,(0:X)) ∈ E.source := reg.mem_toOpenPartialHomeomorph_source d (by simp)
  have fix : E (z,0) = (z,0) := rest a
  have tgt : (z,(0:X)) ∈ E.target := fix ▸ E.map_source src
  have back : E.symm (z,0) = (z,0) := by simpa only [fix] using E.left_inv src
  have sm : ContDiffAt ℝ ∞ E.symm (z,0) := by
    have u : ContDiffAt ℝ ∞ E.symm (E (z,0)) := reg.to_localInverse d (by simp)
    rwa [fix] at u
  have t : Tendsto E.symm (𝓝 (z,(0:X))) (𝓝 (z,(0:X))) := by
    simpa only [back] using sm.continuousAt.tendsto
  obtain ⟨r,pos,h⟩ := Metric.nhds_basis_ball.mem_iff.mp (E.open_source.mem_nhds src)
  have eq : recoverMap H =ᶠ[𝓝 (z,(0:X))] E.symm := by
    filter_upwards [t.eventually (Metric.ball_mem_nhds _ pos),
      E.open_target.eventually_mem tgt] with p hp tp
    have e : (E.symm p).1 = p.1 := by
      change (E (E.symm p)).1 = _
      rw [E.right_inv tp]
    have right : momentum (H p.1) (E.symm p).2 = p.2 := by
      rw [← e]
      exact congrArg Prod.snd (E.right_inv tp)
    refine Prod.ext e.symm (select right ?_)
    intro u sol le
    have g : (p.1,u) ∈ E.source := by
      apply h
      rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,dist_zero_right]
      rw [Prod.dist_eq,max_lt_iff,dist_zero_right,e] at hp
      exact ⟨hp.1,le.trans_lt hp.2⟩
    have image : E (p.1,u) = p := Prod.ext rfl sol
    exact congrArg Prod.snd ((E.left_inv g).symm.trans (congrArg E.symm image))
  refine ⟨sm.congr_of_eventuallyEq eq,?_⟩
  filter_upwards [eq,E.open_target.eventually_mem tgt] with p ep tp
  have h' : E (recoverMap H p) = p := by rw [ep,E.right_inv tp]
  exact congrArg Prod.snd h'

theorem smoothLagrangian (a : Regular H z) :
    ContDiffAt ℝ ∞ (fun p : B × X => lagrangian (H p.1) p.2) (z,0) := by
  have sm := (parameterInverse a).1
  have e : recoverMap H (z,0) = (z,0) :=
    Prod.ext rfl (localBranch a.analytic a.even a.hessian).2.1
  have h : ContDiffAt ℝ ∞ (Function.uncurry H) (recoverMap H (z,0)) := by rw [e]; exact a.smooth
  apply ContDiffAt.sub _ (h.comp (z,0) sm)
  refine ContDiffAt.sum fun i _ => ?_
  exact (contDiffAt_pi.mp sm.snd i).mul (contDiffAt_pi.mp contDiffAt_snd i)

end Gravity.ClockRecursion
