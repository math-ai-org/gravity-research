module
public import Gravity.ClockInstantLeading

/-! Principal time derivative of the density in the four normal projections. -/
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
open TorusBalance (gradient balance divergence dm)
open TorusDensitized (vol)
open TorusEinstein (residual)
open ClockWave (tensor projected)
variable {X : Field} {t : ℝ}

variable (jets : ∀ z, Joint (fun r => J (Y r)) (0,z)) (ch : Charts Y)
  (baseZero : ∀ z i j, Flat (fun r => tensor κ (Y r) i j (0,z)))
  (matter : Flat (fun r => divergence (Y r) (gradient (Y r)) (0,z)))

def principal (κ : ℝ) (X : Field) (k : Index) (p : Event) :=
  2 * (∑ j, M X p 0 j * diff 0 (tensor κ X k j) p) -
    (if k = 0 then ∑ i, ∑ j, M X p i j * diff 0 (tensor κ X i j) p else 0)

include jets ch
theorem tensorJoint (κ : ℝ) (z : Torus) (i j : Index) :
    Joint (fun r => tensor κ (Y r) i j) (0,z) :=
  ((constant 2).mul (curvature (jets z) (TorusADM.chart (split ch.self_of_nhds z)) i j)).add
    ((constant (-2*κ)).mul ((field (jets z) i).mul (field (jets z) j)))

theorem weighted (z : Torus) (i j : Index) : Joint (fun r p => M (Y r) p i j) (0,z) :=
  density (jets z) (TorusADM.chart (split ch.self_of_nhds z)) i j

include baseZero in
theorem currentRate (z : Torus) (k : Index) :
    Leading (fun r => current κ (Y r) k) z (fun r => principal κ (Y r) k (0,z)) := by
  have e := fun i j => leading (tensorJoint jets ch κ z i j) (baseZero z i j)
  have b := (leadingSum fun j => (e k j).mul (weighted jets ch z 0 j)).mul (constant 2)
  unfold current principal
  by_cases l : k = 0
  · simp only [ite_eq_left l]
    exact b.sub (leadingSum fun i => leadingSum fun j => (e i j).mul (weighted jets ch z i j))
  simp only [ite_eq_right l,sub_zero]
  exact b

include matter in
theorem bianchi (k : Index) : Flat (fun r => balance (Y r) (tensor κ (Y r)) k (0,z)) := by
  refine flatCongr (matter.mul ((constant (-4*κ)).mul (field (jets z) k)).atPoint.continuousAt) ?_
  have u : ContinuousAt (fun r : ℝ => (r,(0:ℝ))) 0 := by fun_prop
  filter_upwards [u.tendsto.eventually ch] with r h
  obtain ⟨I,o,t,x,b⟩ := h
  exact ClockWave.offShell (TorusBianchi.region o x b) t k

end Gravity.ClockJoint
