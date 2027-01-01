module
public import Gravity.ClockInstantProjection

/-! In differentiating a current, derivatives of its coefficients
multiply residuals whose values and first variations both vanish. -/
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

variable {u v : ℝ → ℝ}

structure Leading (f : ℝ → Event → ℝ) (z : Torus) (u : ℝ → ℝ) : Prop where
  reg : Joint f (0,z)
  value : Flat (fun r => f r (0,z))
  error : Flat (fun r => diff 0 (f r) (0,z) - u r)

theorem leading (h : Joint f (0,z)) (v : Flat (fun r => f r (0,z))) :
    Leading f z (fun r => diff 0 (f r) (0,z)) :=
  ⟨h,v,by simp [Flat,hasDerivAt_const]⟩

theorem Leading.mul (h : Leading g z u) (a : Joint f (0,z)) :
    Leading (fun r q => f r q * g r q) z (fun r => f r (0,z) * u r) := by
  refine ⟨a.mul h.reg,h.value.mul a.atPoint.continuousAt,flatCongr
    ((h.value.mul (a.partial 0).atPoint.continuousAt).add
      (h.error.mul a.atPoint.continuousAt)) ?_⟩
  filter_upwards [a.timeProduct h.reg] with r e
  simp only [e,mul_sub,add_sub_assoc]

theorem leadingSum {ι : Type} [Fintype ι] {a : ι → ℝ → Event → ℝ} {b : ι → ℝ → ℝ}
    (h : ∀ i, Leading (a i) z (b i)) :
    Leading (fun r q => ∑ i, a i r q) z (fun r => ∑ i, b i r) := by
  refine ⟨ContDiffAt.sum fun i _ => (h i).reg,sumFlat fun i => (h i).value,
    flatCongr (sumFlat fun i => (h i).error) ?_⟩
  filter_upwards [Joint.timeSum fun i => (h i).reg] with r e
  simp only [e,Finset.sum_sub_distrib]

theorem Leading.sub (h : Leading f z u) (a : Leading g z v) :
    Leading (fun r q => f r q - g r q) z (fun r => u r - v r) := by
  have d := h.reg.sub a.reg
  refine ⟨d,flatSub h.value a.value,flatCongr (flatSub h.error a.error) ?_⟩
  filter_upwards [d.lines 0,h.reg.lines 0,a.reg.lines 0] with r w x y
  simp only [w.unique (x.fun_sub y),sub_sub_sub_comm]

theorem Leading.zero (h : Leading f z u) (a : Flat u) : Vanishes f z :=
  ⟨h.reg,h.value,flatCongr (h.error.add a) (Eventually.of_forall fun _ => (sub_add_cancel _ _).symm)⟩

end Gravity.ClockJoint
