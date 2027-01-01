module
public import Gravity.TorusSpacetime

/-! Norm differentiability of a translation after reserving Sobolev
orders. This is used to turn a smooth scale of temporal curves into
a jointly smooth spacetime field. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockSpatial
open TorusModes TorusTranslation TorusGenerator TorusGradient TorusRegularPath
open SpatialEnergy (Op)
open TorusWave (Axis)
open ScalarLocalization (Patch)
open Set Filter Topology
open scoped ContDiff
variable {r s : ℕ} {I : Set ℝ} {t : ℝ}

def along (i : Axis) (r : ℕ) (t : ℝ) : Op H := (rotate (t • axis i)).comp (lower r)

theorem estimate (i : Axis) (r : ℕ) (x : H) (a b : ℝ) :
    ‖along i (r+1) a x - along i (r+1) b x‖ ≤
      ‖(gradient i).comp (lower r)‖ * |a-b| * ‖x‖ := by
  let y := lower r x
  have e : (∫ u in b..a, path i (gradient i y) u) =
      along i (r+1) a x - along i (r+1) b x := by
    have c := TorusGenerator.continuous i (gradient i y)
    rw [← intervalIntegral.integral_interval_sub_left (c.intervalIntegrable 0 a)
      (c.intervalIntegrable 0 b),integrate (TorusBessel.derive i y),integrate (TorusBessel.derive i y),
      sub_sub_sub_cancel_right]
    simp only [path,y,TorusBessel.add,add_comm 1 r]
    rfl
  rw [← e,mul_right_comm]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun u _ => by
    rw [path,normRotate]
    exact ((gradient i).comp (lower r)).le_opNorm _

theorem continuous (i : Axis) (r : ℕ) : Continuous (along i (r+1)) := by
  suffices LipschitzWith ‖(gradient i).comp (lower r)‖₊ (along i (r+1)) from this.continuous
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro a b
  rw [dist_eq_norm,Real.dist_eq]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  exact estimate i r x a b

theorem step (i : Axis) (r : ℕ) (t : ℝ) :
    HasDerivAt (along i (r+1+1)) ((along i (r+1) t).comp (gradient i)) t := by
  let d := fun u => (along i (r+1) u).comp (gradient i)
  have c : Continuous d := (continuous i r).clm_comp continuous_const
  have eq : (fun z => (∫ u in (0:ℝ)..z, d u) + along i (r+1+1) 0) = along i (r+1+1) := by
    funext z
    apply ContinuousLinearMap.ext
    intro x
    let L := ContinuousLinearMap.apply ℝ H x
    change L ((∫ u in (0:ℝ)..z, d u) + along i (r+1+1) 0) = _
    rw [map_add,← L.intervalIntegral_comp_comm (c.intervalIntegrable 0 z)]
    change (∫ u in (0:ℝ)..z, path i (lower (r+1) (gradient i x)) u) +
      along i (r+1+1) 0 x = _
    rw [← TorusBessel.commute,integrate (TorusBessel.derive i (lower (r+1) x))]
    simp only [path,along,ContinuousLinearMap.comp_apply,TorusBessel.add,
      add_comm 1 (r+1),sub_add_cancel]
  have a := (intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 t)
    c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt).add_const (along i (r+1+1) 0)
  rwa [eq] at a

theorem smooth (i : Axis) (r : ℕ) : ContDiff ℝ r (along i (r+1)) := by
  induction r with
  | zero => exact contDiff_zero.mpr (continuous i 0)
  | succ r ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    refine ⟨fun t => (step i r t).differentiableAt,by simp,?_⟩
    rw [show deriv (along i (r+1+1)) = _ from funext (fun t => (step i r t).deriv)]
    exact ih.clm_comp contDiff_const

end Gravity.ClockSpatial
