module
public import Gravity.ClockLieDerivative

/-! A time derivative at fixed position and a derivative along the
trajectory combine by the mean value theorem, with no assumption on
the derivative of the entire trajectory in a function space. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockLie
open SpinRows SpinWave SpinFourier ClockSymbol SpinSymbol ClockBoson
open Set Filter Topology
open scoped ComplexConjugate ComplexInnerProductSpace
variable {ι τ : Type} [Fintype ι] [Fintype τ] {c : ι → ι → ι → ℝ}

open Metric Asymptotics

theorem diagonal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F G : ℝ → ℝ → E) {s : ℝ} {v : E}
    (time : ∀ r t, HasDerivAt (fun w => F w t) (G r t) r)
    (cont : ContinuousAt (Function.uncurry G) (s,s))
    (space : HasDerivAt (F s) v s) :
    HasDerivAt (fun t => F t t) (G s s + v) s := by
  have e : HasDerivAt (fun t => F t t - F s t) (G s s) s := by
    rw [hasDerivAt_iff_isLittleO,isLittleO_iff]
    intro ε he
    obtain ⟨δ,hδ,k⟩ := Metric.continuousAt_iff.mp cont ε he
    filter_upwards [ball_mem_nhds s hδ] with t ht
    have b := (convex_ball s δ).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun r => F r t - r • G s s) (f' := fun r => G r t - G s s) (C := ε)
      (fun r _ => by
        simpa only [one_smul] using! ((time r t).sub
          ((hasDerivAt_id' r).smul_const (G s s))).hasDerivWithinAt)
      (fun r hr => by
        rw [← dist_eq_norm]
        exact (k (x := (r,t)) (by rw [Prod.dist_eq]; exact max_lt hr ht)).le)
      (mem_ball_self hδ) ht
    simp only [sub_self,sub_zero,sub_smul]
    convert b using 2
    abel
  simpa only [sub_add_cancel] using! e.fun_add space

theorem continuousVelocity {G : ℝ → Test ι} (reg : Continuous G)
    {y : ℝ → Space ι} {s : ℝ} (hy : ContinuousAt y s) :
    ContinuousAt (fun z : ℝ × ℝ => velocity c (G z.1) (y z.2)) (s,s) := by
  have dG :=
    ((SchwartzMap.toBoundedContinuousFunctionCLM ℝ (Space ι)
      (Space ι →L[ℝ] ℂ)).continuous.comp
        ((SchwartzMap.fderivCLM ℝ _ _).continuous.comp reg))
  have yc : ContinuousAt (fun z : ℝ × ℝ => y z.2) (s,s) := hy.comp continuousAt_snd
  change ContinuousAt ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm ∘
    (fun z : ℝ × ℝ => fun i => velocity c (G z.1) (y z.2) i)) (s,s)
  apply ContinuousAt.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm.continuous.continuousAt
  refine continuousAt_pi.mpr fun i => ?_
  have ev := (dG.comp continuous_fst).continuousAt.eval yc
  exact Complex.reCLM.continuous.continuousAt.comp
    (ev.clm_apply ((dir c i).continuous.continuousAt.comp yc))

end Gravity.ClockLie
