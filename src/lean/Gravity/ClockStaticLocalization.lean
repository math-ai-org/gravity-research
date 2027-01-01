module
public import Gravity.ClockStaticSmoothTests
public import Gravity.ClockStaticBump

/-! A vanishing local integral against every supported smooth test
determines the density at each point of the open set. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockStatic
open Filter Set Topology MeasureTheory
open TorusModes TorusParseval TorusProfiles TorusFrame TorusContinuous
open TorusRegularPath (Smooth orbit)
open ScalarLocalization (Patch)
open scoped ContDiff
variable {U : Set Torus} {f : Profile}
open TorusCoefficients (average)

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

theorem fundamental (op : IsOpen U) :
    (∀ v ∈ localTests U, average (scalar v * f) = 0) ↔ ∀ z ∈ U, f z = 0 := by
  constructor
  · intro h x hx
    by_contra l
    have p : 0 < f x * f x := mul_self_pos.mpr l
    let V := U ∩ {y | 0 < f x * f y}
    have o : IsOpen V := op.inter (isOpen_lt continuous_const (continuous_const.mul f.continuous))
    obtain ⟨g,sg,s,k,v⟩ := bump o (show x ∈ V from ⟨hx,p⟩)
    have z := h _ (represented sg (s.trans inter_subset_left))
    rw [recovered sg] at z
    let q : Profile := f x • (g*f)
    have non : ∀ y, 0 ≤ q y := by
      intro y
      change 0 ≤ f x * (g y * f y)
      rw [mul_left_comm]
      by_cases b : g y = 0
      · simp [b]
      exact mul_nonneg (k y) (s (subset_closure b)).2.le
    have e : average q = 0 := by unfold q; rw [map_smul,z,smul_zero]
    have a : (⇑q : Torus → ℝ) =ᵐ[volume] fun _ => 0 :=
      (integral_eq_zero_iff_of_nonneg non (TorusCoefficients.integrable q)).mp e
    have u := congrFun (Measure.eq_of_ae_eq a q.continuous continuous_const) x
    change f x * (g x * f x) = 0 at u
    exact p.ne' (by simpa [v] using u)
  intro h v hv
  have z : scalar v * f = 0 := by
    ext x
    by_cases e : scalar v x = 0
    · simp [e]
    simp [h x (hv.2 (subset_closure e))]
  rw [z,map_zero]

theorem vanishing {s : ℕ} (h : 6 ≤ s) {F : ClockLocal.Jet → ℝ} {x : Phase}
    (r : Regular h x F) (op : IsOpen U) :
    (∀ v ∈ localTests U, energy h F v x = 0) ↔ ∀ z ∈ U, F (ClockLocal.jet h x z) = 0 := by
  have b (z : Torus) : ClockApprox.fieldOf h F x z = F (ClockLocal.jet h x z) :=
    TorusComposition.value (fun y => (r.self_of_nhds y).continuousAt) z
  simpa only [b,energy] using (fundamental (f := ClockApprox.fieldOf h F x) op)

end Gravity.ClockStatic
