module
public import Gravity.TorusUniform

/-! Integrate a local conservation law over the period-48 torus.
Spatial terms vanish by Haar invariance. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusIntegral
open TorusUniform TorusPartial TorusParseval TorusGenerator TorusRegularPath
open TorusCoefficients (average)
open HarmonicJets (Index)
open MeasureTheory Filter
open scoped Topology ContDiff

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance : Measure.IsAddRightInvariant volume48 :=
  inferInstanceAs (Measure.IsAddRightInvariant (volume : Measure Torus))

def integral (f : Event → ℝ) (t : ℝ) := ∫ z, f (t,z) ∂volume48
def divergence (u : Index → Event → ℝ) (q : Event) := ∑ i, diff i (u i) q

variable {t : ℝ} {f : Event → ℝ}

theorem continuous (a : At f t) : Continuous (fun z => f (t,z)) :=
  continuous_iff_continuousAt.mpr fun z =>
    (a.continuous z).comp (f := fun z => (t,z)) (by fun_prop)

theorem integrable (a : At f t) : Integrable (fun z => f (t,z)) volume48 :=
  TorusCoefficients.integrable ⟨_,continuous a⟩

theorem represented {v : Family} (d : ContDiffAt ℝ ∞ v (t,0))
    (e : ∀ᶠ u in 𝓝 ((t,0) : SpaceTime), ∀ z : Torus, v u z = f (shift (t,z) u))
    (i : Index) :
    integral (diff i f) t = average (fderiv ℝ v (t,0) (unit i)) := by
  apply integral_congr_ae
  filter_upwards with z
  have eq : f ∘ shift (t,z) =ᶠ[𝓝 ((t,0):SpaceTime)]
      (ContinuousMap.evalCLM ℝ z : C(Torus,ℝ) →L[ℝ] ℝ) ∘ v :=
    e.mono fun _ l => (l z).symm
  refine (DFunLike.congr_fun (eq.fderiv_eq (𝕜 := ℝ)) (unit i)).trans ?_
  exact DFunLike.congr_fun ((ContinuousMap.evalCLM ℝ z).hasFDerivAt.comp _
    (d.differentiableAt (by simp)).hasFDerivAt).fderiv (unit i)

theorem time (a : At f t) : HasDerivAt (integral f) (integral (diff 0 f) t) t := by
  obtain ⟨v,d,e⟩ := a
  rw [represented d e]
  have b := (hasDerivAt_id' t).prodMk (hasDerivAt_const t (0:ScalarLocalization.Patch))
  have u := (d.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t b
  apply (average.hasFDerivAt.comp_hasDerivAt t u).congr_of_eventuallyEq
  filter_upwards [b.continuousAt.eventually e] with r hr
  apply integral_congr_ae
  filter_upwards with z
  simpa [shift,show TorusShift.displacement 0 = 0 from rfl] using (hr z).symm

theorem space (a : At f t) (i : Fin 3) : integral (diff i.succ f) t = 0 := by
  obtain ⟨v,d,e⟩ := a
  rw [represented d e]
  have b : HasDerivAt (fun r : ℝ => (t,r • axis i)) (unit i.succ) 0 := by
    simpa [unit] using (hasDerivAt_const (0:ℝ) t).prodMk ((hasDerivAt_id' (0:ℝ)).smul_const (axis i))
  have u := (d.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 b (by simp)
  apply (average.hasFDerivAt.comp_hasDerivAt 0 u).unique
  apply (hasDerivAt_const (0:ℝ) (integral f t)).congr_of_eventuallyEq
  have q := b.continuousAt.tendsto
  simp only [zero_smul] at q
  filter_upwards [q.eventually e] with r hr
  rw [integral,← integral_add_right_eq_self (μ := volume48)
    (fun z => f (t,z)) (TorusShift.displacement (r • axis i))]
  exact integral_congr_ae (Eventually.of_forall hr)

theorem conservation {u : Index → Event → ℝ} (a : ∀ i, At (u i) t) :
    HasDerivAt (integral (u 0)) (integral (divergence u) t) t := by
  have e : integral (divergence u) t = ∑ i, integral (diff i (u i)) t :=
    integral_finsetSum _ (fun i _ => integrable ((a i).diff i))
  rw [e,Fin.sum_univ_succ,Finset.sum_eq_zero (fun i _ => space (a i.succ) i),add_zero]
  exact time (a 0)

end Gravity.TorusIntegral
