module
public import Gravity.ClockBalance

/-! Commutation of a first variation with spacetime differentiation,
including periodic spatial coordinates. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockWave
open HarmonicJets (Index Vec Two)
open TorusSpacetime (Field)
open TorusParseval (Torus)
open TorusPartial TorusRicci TorusCarrier TorusEinstein TorusRecovery
open TorusBianchi TorusCoordinateField TorusUniform Set Filter Topology
variable {X : Field} {I : Set ℝ} {T : Slab} {N : ℝ → Torus → ℝ}
  {β : ℝ → Torus → TorusADM.Shift} {u : Index → Event → ℝ} {s t : ℝ}
open TorusBalance TorusStressBalance TorusConstraintWave TorusRules TorusCurvature
variable {p : Event} {κ : ℝ}
open TorusRegularPath (SpaceTime)
open scoped ContDiff

def chart (F : ℝ → Event → ℝ) (p : Event) (y : ℝ × SpaceTime) := F y.1 (shift p y.2)

def regular (F : ℝ → Event → ℝ) (p : Event) := ContDiffAt ℝ 2 (chart F p) (0,origin p)

theorem exchange {F : ℝ → Event → ℝ} {v : Event → ℝ}
    (a : regular F p) (h : ∀ᶠ q in 𝓝 p, HasDerivAt (fun r => F r q) (v q) 0)
    (i : Index) : HasDerivAt (fun r => diff i (F r) p) (diff i v p) 0 := by
  let Y := chart F p
  let x : ℝ × SpaceTime := (0,origin p)
  let b : ℝ × SpaceTime := (1,0)
  let c : ℝ × SpaceTime := (0,unit i)
  have a' : ContDiffAt ℝ 2 Y x := a
  have dy := (a'.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have d (w : ℝ × SpaceTime) :=
    (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp x dy.hasFDerivAt
  have n := (a'.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num)).eventually (by norm_num)
  have d₁ (y : SpaceTime) : HasDerivAt (fun r : ℝ => (r,y)) b 0 :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  have d₂ (r : ℝ) := (hasFDerivAt_const (𝕜 := ℝ) r (origin p)).prodMk (hasFDerivAt_id (𝕜 := ℝ) _)
  have w : diff i v p = fderiv ℝ (fderiv ℝ Y) x c b := by
    have l := (d b).comp (origin p) (d₂ 0)
    have eq : v ∘ shift p =ᶠ[𝓝 (origin p)] (fun y => fderiv ℝ Y (0,y) b) := by
      have s : ContinuousAt (shift p) (origin p) := by unfold shift TorusShift.displacement; fun_prop
      have t : Tendsto (shift p) (𝓝 (origin p)) (𝓝 p) := by
        simpa only [TorusPartial.center] using s.tendsto
      filter_upwards [t.eventually h, (d₂ 0).continuousAt.tendsto.eventually n] with y hy hv
      have reg : DifferentiableAt ℝ Y (0,y) := hv.differentiableAt one_ne_zero
      have ve := reg.hasFDerivAt.comp_hasDerivAt 0 (d₁ y)
      exact hy.unique ve
    rw [diff,eq.fderiv_eq (𝕜 := ℝ)]
    exact DFunLike.congr_fun l.fderiv (unit i)
  rw [w,a'.isSymmSndFDerivAt (by norm_num) c b]
  apply ((d c).comp_hasDerivAt 0 (d₁ (origin p))).congr_of_eventuallyEq
  filter_upwards [(d₁ (origin p)).continuousAt.tendsto.eventually n] with r hr
  have l := (hr.differentiableAt one_ne_zero).hasFDerivAt.comp (origin p) (d₂ r)
  exact DFunLike.congr_fun l.fderiv (unit i)

end Gravity.ClockWave
