module
public import Gravity.ClockInstantBianchi

/-! Cauchy derivatives of the background gauge and of a phase
variation in the kernel of both measured differentials. -/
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

def Orbit.family := ClockSpatial.vary h R p.u
def Orbit.signal := ClockJoint.signal R (ClockSpatial.field (order h) p.u)
def Orbit.silent := ClockSlice.silent h (coupling g) p.family 0

theorem Orbit.charts : ClockJoint.Charts p.family :=
  ClockJoint.charts p.law (p.sub T.zero)

theorem Orbit.jets (z : Torus) : Joint (fun r => J (p.family r)) (0,z) :=
  p.law.jets (p.sub T.zero)

include hg sol data
theorem ambient (z : Torus) (i : Index) : diff 0 (TorusRicci.clock R i) (0,z) = 0 := by
  obtain ⟨I,N,β,hi,j,v,a,r,eq⟩ := sol
  obtain ⟨J,o,m,w,b⟩ := TorusADMOpen.extend hi j ((TorusPointwise.equivalence I R).mp v) a
  have l := TorusBianchi.region o w b
  have c := (TorusADMConstraint.equivalence (calibration hg) r l (m T.zero)).mp data
  have con := TorusInitialSlice.constraints r l (m T.zero) b c
  have e := TorusFieldLimit.derive o w b (m T.zero) (eq 0 T.zero)
  have d := TorusPropagation.initial (calibration hg) l (m T.zero) b e
    (TorusInitialSlice.harmonic r l (m T.zero)) con z i
  exact congrFun (congrArg Prod.snd d) 0

theorem Orbit.kernel : p.silent ↔ ClockWave.kernel R p.signal 0 := by
  let v := p.probe hg sol
  exact (ClockSlice.translated h hg data sol v.tangent T.zero (v.jet 0 T.zero)).trans
    (ClockWave.identify h hg data sol v.tangent T.zero)

theorem Orbit.vanish (e : p.silent) (z : Torus) (i j : Index) :
    diff j (p.signal i) (0,z) = 0 := by
  obtain ⟨_,_,a,b,c,_⟩ := ClockWave.background hg data sol
  obtain ⟨_,_,s,d⟩ := (p.probe hg sol).tangent.smooth
  have k := (p.kernel hg sol data).mp e
  have w := ClockWave.initial c (a T.zero) (d _ (s T.zero)) k.1 k.2 z i
  exact congrFun (congrArg Prod.snd w) j

theorem Orbit.clockZero (e : p.silent) (z : Torus) (i : Index) :
    Vanishes (fun r => TorusRicci.clock (p.family r) i) z := by
  let v := p.probe hg sol
  obtain ⟨_,_,_,_,_,_,b,_⟩ := ClockWave.background hg data sol
  have a := (p.kernel hg sol data).mp e
  refine ⟨ClockJoint.contracted (p.jets z) (TorusADM.chart (ClockSlice.split p.charts.self_of_nhds z)) i,
    ClockSlice.clockFlat v.tangent b T.zero a.1 z i,?_,?_⟩
  · change diff 0 (TorusRicci.clock (v.family 0) i) (0,z) = 0
    rw [v.tangent.origin,ambient hg sol data]
  have d := ClockWave.exchange (v.tangent.gauge (0,z) T.zero i)
    ((v.tangent.variation (0,z) T.zero).mono fun _ l => l i) 0
  conv => arg 2; rw [← p.vanish hg sol data e z i 0]
  exact d

end Gravity.ClockApprox.Initial
