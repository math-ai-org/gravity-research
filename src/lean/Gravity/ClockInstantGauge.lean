module
public import Gravity.ClockInstantCross

/-! Identify the mixed derivative measured by a clock when the
initial gauge variation is zero. Its time derivative is not assumed. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockApprox.Initial
open TorusModes TorusLegendre TorusScheme TorusTail
open TorusParseval (K Torus)
open TorusDynamical (lift)
open TorusSpacetime (Field)
open TorusFromData (Evolution)
open TorusCauchy (Data)
open TorusConcrete (model)
open TorusCauchyLimit (coupling)
open HarmonicJets (Index)
open ClockSource (rate gauge adm)
open SpatialEnergy (Op)
open Filter Set Topology LegendreFlow
open scoped ContDiff
variable {s n : ℕ} {B g t : ℝ} {T S : Slab} {I : Set ℝ} {C : Coefficients}
  {L : ℕ → ℝ → Op Phase} {U V W : ℝ → Phase} {D : Data} {R : Field}

variable {h : 6 ≤ 2*n} {x y : Phase} {j : K × Index}
variable (hg : g ≠ 0) (sol : Evolution (coupling g) D T R)
  (op : Operators (2*n) (model (coupling g) h) T (lift (coupling g) h R) L)
  (p : Orbit h g T R x)
open TorusCauchyLimit (calibration nonzero)
open TorusPartial (Event diff)
open TorusCoordinateField (J G)
open ClockJoint (Vanishes Joint)
open ClockSlice (Flat)
open TorusCoefficients (order)
open HarmonicJets (Vec)
open scoped Matrix.Norms.Operator Matrix
variable (data : TorusCanonical.constraints (coupling g) D)
variable (q : Orbit h g T R (clock h g R j))
variable (ins : lift (coupling g) h R 0 ∈ region (system (2*n) (model (coupling g) h)))

def Orbit.speed (i : Index) := diff 0 (p.signal i)
include hg sol data

theorem Orbit.cross (e : ∀ z i, p.signal i (0,z) = 0) (z : Torus) (i : Index) :
    ClockJoint.Cross (fun r => TorusRicci.clock (p.family r) i) z (p.speed i (0,z)) := by
  let v := p.probe hg sol
  obtain ⟨_,_,_,_,_,_,b,_⟩ := ClockWave.background hg data sol
  refine ⟨ClockJoint.contracted (p.jets z)
    (TorusADM.chart (ClockSlice.split p.charts.self_of_nhds z)) i,
    ClockSlice.clockFlat v.tangent b T.zero e z i,?_,?_⟩
  · change diff 0 (TorusRicci.clock (v.family 0) i) (0,z) = 0
    rw [v.tangent.origin,ambient hg sol data]
  exact ClockWave.exchange (v.tangent.gauge (0,z) T.zero i)
    ((v.tangent.variation (0,z) T.zero).mono fun _ l => l i) 0

theorem Orbit.gaugeSlope (e : ∀ z i, p.signal i (0,z) = 0) (z : Torus) (v : Vec) :
    deriv (fun t => deriv (fun r =>
      ClockADM.sampled h (coupling g) (p.family r) t z v) 0) 0 =
      ClockADM.multiplier (coupling g) (G R (0,z)) (fun i => p.speed i (0,z)) v := by
  have d := ClockJoint.multiplierRate (u := fun i => p.speed i (0,z))
    (p.jets z) p.charts.self_of_nhds (p.cross hg sol data e z) (coupling g) v
  have l : p.family 0 = R := (p.probe hg sol).tangent.origin
  rw [l] at d
  refine Eq.trans (Filter.EventuallyEq.deriv_eq ?_) d
  filter_upwards [p.law.opens.mem_nhds (p.sub T.zero)] with t ht
  apply Filter.EventuallyEq.deriv_eq
  exact (p.law.charts ht).mono fun _ a => ClockADM.measure h (nonzero hg) a z v

theorem Orbit.gaugeValue (e : ∀ i, symplectic 0 (clock h g R i) x = 0) :
    ∀ z i, p.signal i (0,z) = 0 := by
  let v := p.probe hg sol
  obtain ⟨_,o,s,w,b,_⟩ := ClockWave.background hg data sol
  obtain ⟨_,_,a,l⟩ := v.tangent.smooth
  apply ClockProbe.reconstruct (X := R) (t := 0) (u := v.gauge)
    ⟨_,o,s T.zero,w,b⟩ (nonzero hg) (l _ (a T.zero))
  intro i
  rw [← v.read hg data sol T.zero,← ClockLocal.linearG v T.zero]
  exact (p.gaugeTest sol i).symm.trans (e i)

end Gravity.ClockApprox.Initial
