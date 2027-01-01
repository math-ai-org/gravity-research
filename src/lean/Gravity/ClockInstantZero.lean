module
public import Gravity.ClockInstantJets

/-! First-order vanishing in the variation parameter of both a
field and its time derivative. -/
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

theorem flatCongr {a b : ℝ → ℝ} (h : Flat a) (e : b =ᶠ[𝓝 0] a) : Flat b :=
  ⟨e.self_of_nhds.trans h.1,h.2.congr_of_eventuallyEq e⟩

theorem flatSub {a b : ℝ → ℝ} (h : Flat a) (k : Flat b) : Flat (fun r => a r - b r) :=
  ⟨by simp [h.1,k.1],by simpa only [sub_zero] using h.2.fun_sub k.2⟩

theorem sumFlat {ι : Type} [Fintype ι] {a : ι → ℝ → ℝ} (h : ∀ i, Flat (a i)) :
    Flat (fun r => ∑ i, a i r) :=
  ⟨by simp [fun i => (h i).1], by
    simpa only [Finset.sum_const_zero] using HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (h i).2)⟩

theorem constant (v : ℝ) : Joint (fun _ _ => v) p := contDiffAt_const

theorem Joint.add (a : Joint f p) (b : Joint g p) :
    Joint (fun r q => f r q + g r q) p := ContDiffAt.add a b

theorem Joint.sub (a : Joint f p) (b : Joint g p) :
    Joint (fun r q => f r q - g r q) p := ContDiffAt.sub a b

theorem Joint.timeProduct (a : Joint f (0,z)) (b : Joint g (0,z)) :
    ∀ᶠ r in 𝓝 (0:ℝ), diff 0 (fun q => f r q * g r q) (0,z) =
      diff 0 (f r) (0,z) * g r (0,z) + f r (0,z) * diff 0 (g r) (0,z) := by
  filter_upwards [(a.mul b).lines 0, a.lines 0, b.lines 0] with _ h l k
  exact h.unique (l.fun_mul k)

theorem Joint.timeSum {ι : Type} [Fintype ι] {a : ι → ℝ → Event → ℝ}
    (h : ∀ i, Joint (a i) (0,z)) :
    ∀ᶠ r in 𝓝 (0:ℝ), diff 0 (fun q => ∑ i, a i r q) (0,z) =
      ∑ i, diff 0 (a i r) (0,z) := by
  have s : Joint (fun r q => ∑ i, a i r q) (0,z) :=
    ContDiffAt.sum fun i _ => h i
  filter_upwards [s.lines 0,eventually_all.mpr fun i => (h i).lines 0] with _ k l
  exact k.unique (HasDerivAt.fun_sum fun i _ => l i)

structure Vanishes (f : ℝ → Event → ℝ) (z : Torus) : Prop where
  reg : Joint f (0,z)
  value : Flat (fun r => f r (0,z))
  time : Flat (fun r => diff 0 (f r) (0,z))

theorem Vanishes.mul (b : Vanishes g z) (a : Joint f (0,z)) :
    Vanishes (fun r q => f r q * g r q) z := by
  refine ⟨a.mul b.reg,b.value.mul a.atPoint.continuousAt,?_⟩
  exact flatCongr ((b.value.mul (a.partial 0).atPoint.continuousAt).add
    (b.time.mul a.atPoint.continuousAt)) (a.timeProduct b.reg)

theorem Vanishes.add (a : Vanishes f z) (b : Vanishes g z) :
    Vanishes (fun r q => f r q + g r q) z := by
  have u := a.reg.add b.reg
  refine ⟨u,a.value.add b.value,flatCongr (a.time.add b.time) ?_⟩
  filter_upwards [u.lines 0,a.reg.lines 0,b.reg.lines 0] with _ d l k
  exact d.unique (l.fun_add k)

theorem sumZero {ι : Type} [Fintype ι] {a : ι → ℝ → Event → ℝ} (h : ∀ i, Vanishes (a i) z) :
    Vanishes (fun r q => ∑ i, a i r q) z :=
  ⟨ContDiffAt.sum fun i _ => (h i).reg,sumFlat fun i => (h i).value,
    flatCongr (sumFlat fun i => (h i).time) (Joint.timeSum fun i => (h i).reg)⟩

theorem Vanishes.rate (a : Vanishes f z) :
    deriv (fun t => deriv (fun r => f r (t,z)) 0) 0 = 0 :=
  (a.reg.exchange 0).unique a.time.2

end Gravity.ClockJoint
