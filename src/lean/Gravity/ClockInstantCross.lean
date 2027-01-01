module
public import Gravity.ClockInstantDirection

/-! If both single derivatives vanish, the mixed derivative of a
weighted sum reads the mixed derivatives with the weights frozen. -/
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
open TorusADM (space Split Spatial)
open TorusCoordinates (Mat)
open TorusADMOpen (time drift)
open TorusJetDensity (good base)
open ClockADM (chartAt multiplier)
open ClockSlice (split correction term factor expansion)
variable {B κ : ℝ}
variable (a : Joint (fun r => J (Y r)) (0,z)) (c : chartAt (Y 0) 0)

structure Cross (f : ℝ → Event → ℝ) (z : Torus) (v : ℝ) : Prop where
  reg : Joint f (0,z)
  value : Flat (fun r => f r (0,z))
  time : diff 0 (f 0) (0,z) = 0
  slope : HasDerivAt (fun r => diff 0 (f r) (0,z)) v 0

variable {v : ℝ}

theorem Cross.mul (d : Cross f z v) (e : Joint g (0,z)) :
    Cross (fun r q => g r q * f r q) z (g 0 (0,z) * v) := by
  have a := d.value.mul (e.partial 0).atPoint.continuousAt
  have b := ClockADM.variationZero e.atPoint.continuousAt d.slope d.time
  refine ⟨e.mul d.reg,d.value.mul e.atPoint.continuousAt,?_,?_⟩
  · rw [(e.timeProduct d.reg).self_of_nhds,d.time]
    have k : f 0 (0,z) = 0 := d.value.1
    simp [k]
  have h := a.2.fun_add b
  rw [zero_add] at h
  exact h.congr_of_eventuallyEq (e.timeProduct d.reg)

theorem crossSum {a : Index → ℝ → Event → ℝ} {b : Vec} (h : ∀ i, Cross (a i) z (b i)) :
    Cross (fun r q => ∑ i, a i r q) z (∑ i, b i) := by
  have e := Joint.timeSum fun i => (h i).reg
  exact ⟨sum fun i => (h i).reg,sumFlat fun i => (h i).value,
    e.self_of_nhds.trans (by simp [fun i => (h i).time]),
    (HasDerivAt.fun_sum fun i _ => (h i).slope).congr_of_eventuallyEq e⟩

theorem Cross.rate (d : Cross f z v) :
    deriv (fun t => deriv (fun r => f r (t,z)) 0) 0 = v :=
  (d.reg.exchange 0).unique d.slope

theorem multiplierRate {u : Vec} (a : Joint (fun r => J (Y r)) (0,z))
    (c : chartAt (Y 0) 0)
    (d : ∀ i, Cross (fun r => TorusRicci.clock (Y r) i) z (u i)) (B : ℝ) (b : Vec) :
    deriv (fun t => deriv (fun r =>
      multiplier B (G (Y r) (t,z)) (C (Y r) (t,z)) b) 0) 0 =
      multiplier B (G (Y 0) (0,z)) u b :=
  ((crossSum fun i => (d i).mul (rowJoint a c b i)).mul (scaleJoint a c B)).rate

end Gravity.ClockJoint
