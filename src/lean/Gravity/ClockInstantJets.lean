module
public import Gravity.ClockInstantPair

/-! On a single slice, spatial derivatives preserve first-order zeros.
Exchange of the time and variation derivatives uses only local smoothness. -/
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

open TorusShift (displacement)
open TorusGenerator (axis)

theorem Joint.restrict (a : Joint f (0,z)) (i : Index) :
    ContDiffAt ℝ ∞ (Function.uncurry (fun r t => f r (line (0,z) i t))) (0,0) := by
  cases i using Fin.cases with
  | zero =>
    have b := (show ContDiffAt ℝ ∞ _ _ from a).comp (f := fun x : ℝ × ℝ =>
      (x.1,x.2,(0 : ScalarLocalization.Patch))) (0,0) (by fun_prop)
    simp only [Function.comp_def,shift,show displacement 0 = 0 from rfl,add_zero] at b
    exact b
  | succ i =>
    let l := fun x : ℝ × ℝ => (x.1,(0:ℝ),x.2 • axis i)
    have e : l (0,0) = (0,origin (0,z)) := by simp [l,origin]
    have d := (show ContDiffAt ℝ ∞ _ _ from a)
    rw [← e] at d
    exact d.comp (f := l) (0,0) (by unfold l; fun_prop)

theorem Joint.lines (a : Joint f (0,z)) (i : Index) :
    ∀ᶠ r in 𝓝 (0:ℝ), HasDerivAt (fun t => f r (line (0,z) i t)) (diff i (f r) (0,z)) 0 := by
  let F := fun x : ℝ × SpaceTime => f x.1 (shift (0,z) x.2)
  have b := (show ContDiffAt ℝ ∞ F (0,origin (0,z)) from a).of_le
    (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
  have v : ContinuousAt (fun r : ℝ => (r,origin (0,z))) 0 := by fun_prop
  filter_upwards [v.tendsto.eventually (b.eventually (by norm_num))] with r hr
  have c : DifferentiableAt ℝ (f r ∘ shift (0,z)) (origin (0,z)) :=
    (hr.differentiableAt one_ne_zero).comp (f := fun x => (r,x)) _ (by fun_prop)
  cases i using Fin.cases with
  | zero =>
    have t := c.hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) (0:ScalarLocalization.Patch)))
    simp only [Function.comp_def,shift,show displacement 0 = 0 from rfl,add_zero] at t
    exact t
  | succ i =>
    have t : HasDerivAt (fun r : ℝ => ((0:ℝ),r • axis i)) (0,axis i) 0 := by
      simpa using (hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk ((hasDerivAt_id' (0:ℝ)).smul_const (axis i))
    exact c.hasFDerivAt.comp_hasDerivAt_of_eq 0 t (by simp [origin])

theorem Joint.exchange (a : Joint f (0,z)) (i : Index) :
    HasDerivAt (fun r => diff i (f r) (0,z))
      (deriv (fun t => deriv (fun r => f r (line (0,z) i t)) 0) 0) 0 :=
  (ClockSpatial.mixed (f := fun r t => f r (line (0,z) i t))
    ((a.restrict i).of_le (by simp))).congr_of_eventuallyEq ((a.lines i).mono fun _ d => d.deriv.symm)

theorem Joint.spatial (a : Joint f (0,z)) (h : ∀ y, Flat (fun r => f r (0,y))) (i : Fin 3) :
    Flat (fun r => diff i.succ (f r) (0,z)) := by
  have w : (fun t => f 0 (line (0,z) i.succ t)) = fun _ => 0 := funext fun _ => (h _).1
  have d : (fun t => deriv (fun r => f r (line (0,z) i.succ t)) 0) = fun _ => 0 :=
    funext fun _ => (h _).2.deriv
  exact ⟨(a.lines i.succ).self_of_nhds.deriv.symm.trans (by rw [w,deriv_const]),
    by simpa only [d,deriv_const] using a.exchange i.succ⟩

end Gravity.ClockJoint
