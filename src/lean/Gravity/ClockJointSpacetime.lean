module
public import Gravity.ClockOffScalar

/-! Smooth dependence on both the perturbation parameter and the
spacetime point, in local translation coordinates. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockJoint
open HarmonicJets (Index)
open TorusParseval (Torus)
open TorusSpacetime (Field)
open TorusRegularPath (SpaceTime)
open TorusPartial TorusCoordinateField TorusRicci TorusJetDensity
open TorusBalance (gradient)
open TorusDensitized (entry)
open TorusBianchi (Region)
open TorusLocal (Point)
open ClockADM (chartAt)
open Set Filter Topology
open scoped Matrix.Norms.Operator Matrix ContDiff
variable {I : Set ℝ} {X Z : Field} {p : Event} {t : ℝ} {Y : ℝ → Field}

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → Event → E}

def Joint (f : ℝ → Event → E) (p : Event) :=
  ContDiffAt ℝ ∞ (fun y : ℝ × SpaceTime => f y.1 (shift p y.2)) (0,origin p)

theorem Joint.comp (a : Joint f p) {g : E → F} (h : ContDiffAt ℝ ∞ g (f 0 p)) :
    Joint (fun r q => g (f r q)) p := by
  rw [← center p] at h
  exact h.comp (f := fun y : ℝ × SpaceTime => f y.1 (shift p y.2)) (0,origin p) a

theorem Joint.atPoint (a : Joint f p) : ContDiffAt ℝ ∞ (fun r => f r p) 0 := by
  unfold Joint at a
  simpa only [Function.comp_def,TorusPartial.center] using
    a.comp (f := fun r => (r,origin p)) 0 (by fun_prop)

theorem Joint.partial (a : Joint f p) (i : Index) :
    Joint (fun r => diff i (f r)) p := by
  let g := fun y : ℝ × SpaceTime => f y.1 ∘ shift p
  let x := ((0:ℝ),origin p)
  unfold Joint at *
  simp only [translated]
  have h : ContDiffAt ℝ ∞ (Function.uncurry g) (x,x.2) :=
    a.comp (f := fun z : (ℝ × SpaceTime) × SpaceTime => (z.1.1,z.2)) (x,x.2) (by fun_prop)
  exact (h.fderiv (g := Prod.snd) contDiffAt_snd (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem Joint.scalar {f : ℝ → Event → ℝ} (a : Joint f p) : ClockWave.regular f p :=
  (show ContDiffAt ℝ ∞ _ _ from a).of_le (by simp)

theorem jet (o : IsOpen I) (x : TorusSpacetime.Smooth I X) (z : TorusSpacetime.Smooth I Z)
    (t : p.1 ∈ I) : Joint (fun r => J (ClockSpatial.line X Z r)) p := by
  have v := jetSmooth o x t
  have w := jetSmooth o z t
  unfold smooth at v w
  have a : ContDiffAt ℝ ∞ (fun y : ℝ × SpaceTime =>
      J X (shift p y.2) + y.1 • J Z (shift p y.2)) (0,origin p) :=
    (v.comp (f := Prod.snd) ((0:ℝ),origin p) contDiffAt_snd).add
      (contDiffAt_fst.smul (w.comp (f := Prod.snd) ((0:ℝ),origin p) contDiffAt_snd))
  apply a.congr_of_eventuallyEq
  filter_upwards [(show ContinuousAt (fun y : ℝ × SpaceTime => y.2.1) (0,origin p)
    by fun_prop) (o.mem_nhds t)] with y hy
  exact ClockSpatial.jetLine x z hy y.1 _

theorem metric {Y : ℝ → Field} (a : Joint (fun r => J (Y r)) p) :
    ContDiffAt ℝ ∞ (fun r => G (Y r) p) 0 :=
  (a.comp (g := base) TorusJetSmooth.field.contDiffAt).atPoint

end Gravity.ClockJoint
