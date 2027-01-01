module
public import Gravity.ClockJointLimit
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Construct the limiting C¹ curve from bounded finite insertion
rates. Extend it by a line at both endpoints of the closed slab. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockTangent
open ClockQuadratureTime Set Filter MeasureTheory Topology
variable {T : Slab} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem primitive {F D : ℕ → ℝ → E} {f d : ℝ → E} {L : ℝ}
    (reg : ∀ᶠ m in atTop, ContinuousOn (D m) T.closed ∧
      ∀ t ∈ T.closed, HasDerivAt (F m) (D m t) t ∧ ‖D m t‖ ≤ L)
    (value : ∀ t ∈ T.closed, Tendsto (fun m => F m t) atTop (𝓝 (f t)))
    (slope : ∀ t ∈ T.closed, Tendsto (fun m => D m t) atTop (𝓝 (d t)))
    (cont : ContinuousOn d T.closed) :
    ∃ y : Curve T.lo T.hi E, EqOn y.val f T.closed ∧ y.slope = d := by
  let clip := projIcc T.lo T.hi T.ordered
  let g := fun t => d (clip t)
  have c : Continuous g := (continuousOn_iff_continuous_domRestrict.mp cont).comp continuous_projIcc
  have e : EqOn g d T.closed := by
    intro t ht
    simp [g,clip,projIcc_of_mem T.ordered ht]
  refine ⟨⟨fun t => (∫ s in T.lo..t, g s) + f T.lo,d,?_,cont⟩,?_,rfl⟩
  · intro t ht
    rw [← e ht]
    exact (intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _)
      c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt).add_const _
  intro t ht
  have sub : uIcc T.lo t ⊆ T.closed := by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc_right ht.2
  have s : Ioc T.lo t ⊆ T.closed :=
    (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
  have lim : Tendsto (fun m => ∫ r in Ioc T.lo t, D m r) atTop (𝓝 (∫ r in Ioc T.lo t, d r)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => L) ?_ ?_
      (integrableOn_const (by finiteness)) ?_
    · exact reg.mono fun _ a => (a.1.mono s).aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [reg] with m a
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact (a.2 r (s hr)).2
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact slope r (s hr)
  change (∫ r in T.lo..t, g r) + f T.lo = f t
  rw [intervalIntegral.integral_congr (e.mono sub),intervalIntegral.integral_of_le ht.1]
  apply eq_sub_iff_add_eq.mp
  refine tendsto_nhds_unique lim (((value t ht).sub
    (value _ (left_mem_Icc.mpr T.ordered))).congr' ?_)
  filter_upwards [reg] with m a
  rw [← intervalIntegral.integral_of_le ht.1]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r hr => (a.2 r (sub hr)).1)
    (a.1.mono sub).intervalIntegrable).symm
end Gravity.ClockTangent
