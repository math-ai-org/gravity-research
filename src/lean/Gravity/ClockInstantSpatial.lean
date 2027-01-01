module
public import Gravity.ClockInstantZero

/-! A spatial derivative of the shift correction preserves both
vanishing conditions. No field equation at nearby times is used. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockJoint
open HarmonicJets (Index Vec Two)
open TorusParseval (Torus)
open TorusSpacetime (Field)
open TorusRegularPath (SpaceTime)
open TorusPartial TorusCoordinateField
open ClockSlice (Flat)
open Set Filter Topology
open scoped Matrix.Norms.Operator Matrix ContDiff
variable {z : Torus} {f g : ℝ → Event → ℝ} {p : Event} {Y : ℝ → Field}

theorem commuteTwo {f : Event → ℝ} (a : ContDiffAt ℝ 2 (f ∘ shift p) (origin p)) (i j : Index) :
    diff i (diff j f) p = diff j (diff i f) p := by
  have u (i j : Index) : diff i (diff j f) p =
      fderiv ℝ (fderiv ℝ (f ∘ shift p)) (origin p) (unit i) (unit j) := by
    have e : diff j f ∘ shift p =
        fun u => fderiv ℝ (f ∘ shift p) u (unit j) := funext fun u => translated f p u j
    have h := ((show ContDiffAt ℝ 2 _ _ from a).fderiv_right (m := 1)
      (by norm_num)).differentiableAt (by simp)
    have m := (ContinuousLinearMap.apply ℝ ℝ (unit j)).hasFDerivAt.comp (origin p) h.hasFDerivAt
    rw [diff,e]
    exact DFunLike.congr_fun m.fderiv (unit i)
  rw [u,u]
  exact (show ContDiffAt ℝ 2 _ _ from a).isSymmSndFDerivAt (by simp) _ _

theorem Joint.commute (a : Joint f p) (i j : Index) :
    ∀ᶠ r in 𝓝 (0:ℝ), diff i (diff j (f r)) p = diff j (diff i (f r)) p := by
  let F := fun x : ℝ × SpaceTime => f x.1 (shift p x.2)
  have b := (show ContDiffAt ℝ ∞ F (0,origin p) from a).of_le
    (show (2 : WithTop ℕ∞) ≤ ∞ by simp)
  have v : ContinuousAt (fun r : ℝ => (r,origin p)) 0 := by fun_prop
  filter_upwards [v.tendsto.eventually (b.eventually (by norm_num))] with r hr
  exact commuteTwo (hr.comp (f := fun x => (r,x)) _ (by fun_prop)) i j

theorem spatialZero (h : ∀ y, Vanishes f y) (z : Torus) (i : Fin 3) :
    Vanishes (fun r => diff i.succ (f r)) z := by
  have a := (h z).reg
  exact ⟨a.partial _,a.spatial (fun y => (h y).value) i,
    flatCongr ((a.partial 0).spatial (fun y => (h y).time) i) (a.commute 0 i.succ)⟩

end Gravity.ClockJoint
