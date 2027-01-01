module
public import Gravity.ClockInstantCorrection

/-! A common coordinate neighborhood of the variation and the initial
slice permits substitution into mixed derivatives. -/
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

def Charts (Y : ℝ → Field) :=
  ∀ᶠ u : ℝ × ℝ in 𝓝 (0,0), chartAt (Y u.1) u.2

open ClockSpatial (Variation vary smoothField smoothLine nearby)
theorem charts {s : ℕ} {h : 6 ≤ s} {I : Set ℝ} {X : Field} {u : ℝ → TorusModes.Phase}
    (m : Variation B h I X u) (t : (0:ℝ) ∈ I) : Charts (vary h X u) := by
  have z := smoothField (TorusCoefficients.order h) m.opens m.smooth
  have d := nearby m.spacetime (m.adm _ t) z t
  rw [nhds_prod_eq] at d
  obtain ⟨P,hp,V,hv,e⟩ := Filter.mem_prod_iff.mp d
  unfold Charts
  rw [nhds_prod_eq]
  apply Filter.mem_prod_iff.mpr
  refine ⟨P,hp,I ∩ interior V,inter_mem (m.opens.mem_nhds t) (interior_mem_nhds.mpr hv),?_⟩
  rintro ⟨r,y⟩ ⟨hr,hy⟩
  exact ⟨I ∩ interior V,m.opens.inter isOpen_interior,hy,
    fun a ha => smoothLine m.spacetime z r a ha.1,
    fun a ha => e (show (r,a) ∈ P ×ˢ V from ⟨hr,interior_subset ha.2⟩)⟩

theorem Vanishes.congr (a : Vanishes f z)
    (d : ∀ᶠ u : ℝ × ℝ in 𝓝 (0,0), ∀ y, g u.1 (u.2,y) = f u.1 (u.2,y)) :
    Vanishes g z := by
  have b : Joint g (0,z) := by
    apply ContDiffAt.congr_of_eventuallyEq a.reg
    have h : ContinuousAt (fun x : ℝ × SpaceTime => (x.1,x.2.1)) (0,origin (0,z)) := by fun_prop
    filter_upwards [h.tendsto.eventually d] with x e
    exact e _
  rw [nhds_prod_eq] at d
  obtain ⟨P,hp,V,hv,e⟩ := Filter.mem_prod_iff.mp d
  have v (r : ℝ) (hr : r ∈ P) : (fun t => g r (t,z)) =ᶠ[𝓝 0] (fun t => f r (t,z)) :=
    Filter.mem_of_superset hv fun t ht => e (show (r,t) ∈ P ×ˢ V from ⟨hr,ht⟩) z
  refine ⟨b,flatCongr a.value ?_,flatCongr a.time ?_⟩
  · filter_upwards [hp] with r hr
    exact (v r hr).self_of_nhds
  filter_upwards [hp,b.lines 0,a.reg.lines 0] with r hr u w
  exact u.unique (w.congr_of_eventuallyEq (v r hr))

end Gravity.ClockJoint
