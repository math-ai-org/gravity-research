module
public import Gravity.ClockLegendreInverse

/-! Choose the inverse germ at zero coherently as the background
changes. A nearest root exists locally by injectivity and continuity.
No global convexity or global Legendre inverse is assumed. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion
open ClockKinetic Filter Topology Set
open scoped ContDiff

def nearest (F : X → X) (x y : X) :=
  F y = x ∧ ∀ z, F z = x → ‖y‖ ≤ ‖z‖

open Classical in
def branch (F : X → X) (x : X) : X :=
  if h : ∃ y, nearest F x y then h.choose else 0

theorem select {F : X → X} {x y : X} (h : F y = x)
    (small : ∀ z, F z = x → ‖z‖ ≤ ‖y‖ → z = y) : branch F x = y := by
  have a : nearest F x y := by
    refine ⟨h,fun z eq => ?_⟩
    by_cases hz : ‖z‖ ≤ ‖y‖
    · exact (congrArg norm (small z eq hz)).symm.le
    exact le_of_not_ge hz
  have r : ∃ z, nearest F x z := ⟨y,a⟩
  rw [branch,dite_eq_left r]
  exact small _ r.choose_spec.1 (r.choose_spec.2 y h)

theorem branchLocal {F g : X → X} (reg : ContinuousAt g 0) (hz : g 0 = 0)
    (left : ∀ᶠ y in 𝓝 0, g (F y) = y)
    (right : ∀ᶠ x in 𝓝 0, F (g x) = x) : branch F =ᶠ[𝓝 0] g := by
  obtain ⟨r,pos,h⟩ := Metric.nhds_basis_ball.mem_iff.mp left
  have t : Tendsto g (𝓝 0) (𝓝 0) := by simpa only [hz] using reg.tendsto
  filter_upwards [right,t.eventually (Metric.ball_mem_nhds _ pos)] with x hx hr
  apply select hx
  intro z eq m
  have y : z ∈ Metric.ball 0 r := by
    rw [dist_zero_right] at hr
    rw [Metric.mem_ball,dist_zero_right]
    exact m.trans_lt hr
  exact (show g (F z) = z from h y).symm.trans (congrArg g eq)

def inverse (H : X → ℝ) := branch (momentum H)
def lagrangian (H : X → ℝ) (x : X) :=
  (∑ i, inverse H x i * x i) - H (inverse H x)

variable {H : X → ℝ}
theorem gradientZero (h : AnalyticAt ℝ H 0) (even : ∀ᶠ x in 𝓝 (0:X), H (-x) = H x) :
    momentum H 0 = 0 := by
  change coordinates (fderiv ℝ H 0) = 0
  rw [evenOrigin h.differentiableAt even,map_zero]

theorem localBranch (h : AnalyticAt ℝ H 0) (even : ∀ᶠ x in 𝓝 (0:X), H (-x) = H x)
    (nd : Function.Injective (fderiv ℝ (fderiv ℝ H) 0)) :
    AnalyticAt ℝ (inverse H) 0 ∧ inverse H 0 = 0 ∧
      (∀ᶠ v in 𝓝 0, momentum H (inverse H v) = v) ∧
      (∀ᶠ y in 𝓝 0, inverse H (momentum H y) = y) := by
  obtain ⟨p,a,z,r,l⟩ := inverseGradient h even nd
  have b : inverse H =ᶠ[𝓝 0] p := branchLocal a.continuousAt z l r
  have m : Tendsto (momentum H) (𝓝 0) (𝓝 0) := by
    simpa only [gradientZero h even] using (analyticGradient h).continuousAt.tendsto
  refine ⟨a.congr b.symm,b.eq_of_nhds.trans z,?_,?_⟩
  · filter_upwards [b,r] with v hv rv
    rw [hv,rv]
  filter_upwards [m.eventually b,l] with y hy ly
  rw [hy,ly]

end Gravity.ClockRecursion
