module
public import Gravity.ClockDivergence

/-! From weak closure on local solutions of the geometric constraints
to a classification of f on the whole analytic domain. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockKinetic
open MeasureTheory Filter Topology Set
open scoped ContDiff
namespace Plane

namespace Data
variable (p : Data) {W : Set Patch} (op : IsOpen W) (hw : 0 ∈ W)

theorem analytic {z : Patch} (a : AnalyticAt ℝ p.a (coord p.w z))
    (φ : AnalyticAt ℝ p.φ (coord p.w z)) (y : AnalyticAt ℝ p.Y (coord p.w z)) :
    (p.chart op hw).analytic p.metric p.field z := by
  have t := (coord p.w).analyticAt z
  have s (r : ℝ) : AnalyticAt ℝ (p.scale r) z :=
    (analyticAt_const.fun_mul (a.fun_comp t)).rexp'
  refine ⟨φ.fun_comp t, (s (-3)).fun_smul (y.fun_comp t), s 3,
    ?_,fun _ _ => (s (-1)).fun_mul analyticAt_const,
    fun _ _ _ => (a.deriv.fun_comp t).fun_mul analyticAt_const,
    fun _ => ((s (-1)).fun_mul (φ.deriv.fun_comp t)).fun_mul analyticAt_const⟩
  intro i j
  by_cases eq : i = j
  · subst j; simpa [metric] using s 2
  simp [metric,eq,analyticAt_const]

theorem lift {Ω : Set X} (openΩ : IsOpen Ω) {f : X → ℝ} {b c e U : ℝ}
    (hx : physical p.a p.Y 0 ∈ Ω)
    (h : ∀ᶠ t in 𝓝 0, constraints f b c e U p.w p.a p.φ p.Y t) :
    ∃ V : Set Patch, ∃ vo : IsOpen V, ∃ hv : 0 ∈ V, (p.chart vo hv).solution Ω f b c e U := by
  have ct : Tendsto (coord p.w) (𝓝 0) (𝓝 0) := by
    simpa using (coord p.w).continuous.tendsto (0 : Patch)
  have s : ∀ᶠ t in 𝓝 (0:ℝ), physical p.a p.Y t ∈ Ω :=
    p.momA.continuousAt.eventually (openΩ.eventually_mem hx)
  obtain ⟨V,sub,vo,hv⟩ := mem_nhds_iff.mp (ct.eventually (s.and (p.aa.eventually_analyticAt.and
    (p.aφ.eventually_analyticAt.and (p.aY.eventually_analyticAt.and h)))))
  refine ⟨V,vo,hv,p.metric,p.field,fun z hz => ?_⟩
  obtain ⟨m,a,φ,y,sol⟩ := sub hz
  exact ⟨m,p.analytic vo hv a φ y,p.geometric vo hv a.differentiableAt φ.differentiableAt,
    (p.reduced vo hv a φ y f b c e U).mpr sol⟩

end Data
end Plane

theorem fromConstraints {Ω : Set X} (op : IsOpen Ω) (con : IsPreconnected Ω) (hz : 0 ∈ Ω)
    {f : X → ℝ} (reg : AnalyticOnNhd ℝ f Ω)
    (even : ∀ᶠ x in 𝓝 (0 : X), f (-x) = f x)
    (nd : Function.Injective (fderiv ℝ (fderiv ℝ f) 0))
    {b c e U : ℝ} (hc : c ≠ 0)
    (closed : ∀ q : Chart, q.solution Ω f b c e U → q.closed f b c e)
    (live : ∃ q : Chart, q.solution Ω f b c e U ∧ V f q.center ≠ 0 ∧ ∃ i, q.slope i ≠ 0) :
    e = 0 ∧ b ≠ 0 ∧ ∃ A Z : ℝ, A ≠ 0 ∧ Z ≠ 0 ∧ b*A = -2*c*Z ∧
      (∀ x ∈ Ω, f x = f 0 + kinetic A Z x) ∧
      ∀ x ∈ Ω, ∀ (T : I → X) (u : I → ℝ) i, response f b c e x T u i =
        b*A*(2*divP T i - x 6*u i) := by
  refine Plane.classify (U := U) op con hz reg even nd hc ?_ ?_
  · intro p hx h
    obtain ⟨W,ow,hw,sol⟩ := p.lift op hx h
    exact ⟨W,ow,hw,closed _ sol⟩
  obtain ⟨q,h,v,g⟩ := live
  obtain ⟨smooth,qx⟩ := q.regular h
  exact ⟨q,smooth,qx,closed q h,v,g⟩

end Gravity.ClockKinetic
