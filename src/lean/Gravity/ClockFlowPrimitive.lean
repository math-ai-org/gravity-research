module
public import Gravity.ClockCompleteFlow
public import Gravity.TorusComposition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Use a fixed unit interval for both signs of the physical time.
After rescaling, integration is a bounded linear map on paths. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockFlow
open Filter Set Topology Metric
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {v : E → E} {X : ℝ → E → E}
open MeasureTheory
abbrev Unit := Icc (0:ℝ) 1
abbrev Paths (E : Type) [TopologicalSpace E] := C(Unit,E)
def clip := projIcc (0:ℝ) 1 zero_le_one

def integrate (f : Paths E) : Paths E where
  toFun t := ∫ s in (0:ℝ)..(t:ℝ), f (clip s)
  continuous_toFun := by
    have c : Continuous (fun s => f (clip s)) := f.continuous.comp continuous_projIcc
    have k : Continuous (fun t => ∫ s in (0:ℝ)..t, f (clip s)) := by
      refine continuous_iff_continuousAt.mpr fun t => ?_
      exact (intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 t)
        c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt).continuousAt
    exact k.comp continuous_subtypeVal

def primitive : Paths E →L[ℝ] Paths E :=
  let L : Paths E →ₗ[ℝ] Paths E := {
    toFun := integrate
    map_add' := fun f g => ContinuousMap.ext fun t =>
      intervalIntegral.integral_add
        ((f.continuous.comp continuous_projIcc).intervalIntegrable _ _)
        ((g.continuous.comp continuous_projIcc).intervalIntegrable _ _)
    map_smul' := fun r f => ContinuousMap.ext fun t =>
      intervalIntegral.integral_smul r (fun s => f (clip s)) }
  L.mkContinuous 1 fun f => by
    rw [one_mul]
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro t
    change ‖∫ s in (0:ℝ)..(t:ℝ), f (clip s)‖ ≤ _
    have k := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := (t:ℝ))
      (fun s _ => f.norm_coe_le_norm (clip s))
    exact k.trans (mul_le_of_le_one_right (norm_nonneg _) (by
      rw [sub_zero,abs_of_nonneg t.property.1];exact t.property.2))

def picard (v : E → E) := (primitive (E := E)) ∘ TorusComposition.compose v

theorem smoothPicard (d : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (picard v) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  exact primitive.contDiff.contDiffAt.comp p (TorusComposition.smooth fun _ => d.contDiffAt)

def arc (q : Solves v X) (t : ℝ) (x : E) : Paths E where
  toFun s := X (t*s) x
  continuous_toFun := by
    have c : Continuous (fun r => X r x) :=
      continuous_iff_continuousAt.mpr fun r => (q.ode r x).continuousAt
    exact c.comp (continuous_const.mul continuous_subtypeVal)

theorem equation (q : Solves v X) (d : ContDiff ℝ ∞ v) (t : ℝ) (x : E) :
    arc q t x - ContinuousMap.const _ x = t • picard v (arc q t x) := by
  apply ContinuousMap.ext
  intro u
  let f := fun r => X (t*r) x
  have a (r : ℝ) : HasDerivAt f (t • v (f r)) r := by
    simpa only [mul_one] using! (q.ode (t*r) x).scomp r ((hasDerivAt_id' r).const_mul t)
  have c : Continuous (fun r => t • v (f r)) :=
    continuous_const.smul (d.continuous.comp
      (continuous_iff_continuousAt.mpr fun r => (a r).continuousAt))
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => a r)
    (c.intervalIntegrable 0 (u:ℝ))
  rw [intervalIntegral.integral_smul] at e
  have e₀ : f 0 = x := by simp [f,q.start]
  rw [e₀] at e
  refine e.symm.trans (congrArg (t • ·) ?_)
  apply intervalIntegral.integral_congr
  intro r hr
  have l : r ∈ Unit := uIcc_subset_Icc (left_mem_Icc.mpr zero_le_one) u.property hr
  change v (f r) = TorusComposition.compose v (arc q t x) (clip r)
  rw [clip,projIcc_of_mem zero_le_one l,TorusComposition.value (fun _ => d.continuous.continuousAt)]
  rfl

end Gravity.ClockFlow
