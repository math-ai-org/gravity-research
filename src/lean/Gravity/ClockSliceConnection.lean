module
public import Gravity.ClockSliceData

/-! Spatial connection matrices are insensitive to the completion of
the time row of the metric velocity. In particular, the Cauchy chart
computes the right Gauss data without imposing a harmonic condition. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockSlice
open TorusPartial TorusCoordinateField TorusBianchi
open TorusSpacetime (Field)
open HarmonicJets (Index Vec)
open TorusParseval (Torus)
open TorusADMOpen (time drift)
open TorusCauchy (Data dx lie)
open TorusADM (space Split Shift Spatial)
open TorusCoordinates (Mat)
open ClockADM (chartAt)
open Set Filter Topology
open scoped Matrix.Norms.Operator Matrix
variable {X : Field} {t : ℝ}

open TorusCauchy (first)
open TorusJetDensity (tangent)

theorem spatialJet (a : chartAt X t) (z : Torus) (i : Fin 3) :
    first (data a) z i.succ = tangent (J X (t,z)) i.succ := by
  obtain ⟨_,_,ht,v,_⟩ := id a
  rw [TorusSliceDiff.direction,← metricDiff v (p := (t,z)) ht,
    spatial (metricSmooth v ht)]
  rw [show TorusCauchy.metric (data a) = _ from funext (metric a)]

theorem timeJet (a : chartAt X t) (z : Torus) (i j : Fin 3) :
    first (data a) z 0 i.succ j.succ = tangent (J X (t,z)) 0 i.succ j.succ := by
  rw [TorusCauchy.fixed]
  change 2 * time X t z *
    ((spatialSpeed X t z i j - lie (empty a) z i j) / (2*time X t z)) +
    lie (empty a) z i j = spatialSpeed X t z i j
  have n := (split a z).lapse
  field_simp
  ring

theorem lower (a : chartAt X t) (z : Torus) (i : Fin 3) :
    TorusConnection.lower (first (data a) z) i.succ =
    TorusConnection.lower (tangent (J X (t,z))) i.succ := by
  ext j k
  have l := TorusCauchy.speedSym (data a) z 0 i.succ
  have r := TorusJetDensity.sym (J X (t,z)) 0 0 i.succ
  cases j using Fin.cases <;> cases k using Fin.cases <;>
    simp only [TorusConnection.lower,Matrix.of_apply,spatialJet a,timeJet a,l,r,add_sub_cancel_right]

theorem connection (a : chartAt X t) (z : Torus) (i : Fin 3) :
    TorusCauchy.connection (data a) i z = A X i.succ (t,z) := by
  rw [TorusCauchy.connection,TorusConnection.gamma,metric a,lower a]
  rfl

theorem curvature (a : chartAt X t) (z : Torus) :
    TorusCauchy.curvature (data a) z =
      TorusSpatialConstraint.restrict (TorusBianchi.curvature X (t,z)) := by
  obtain ⟨_,o,ht,u,b⟩ := id a
  have w (i : Fin 3) := smoothA (TorusBianchi.region o u b) (p := (t,z)) ht i.succ
  have e (i : Fin 3) : TorusCauchy.connection (data a) i = fun y => A X i.succ (t,y) :=
    funext fun y => connection a y i
  funext i j
  simp only [TorusSpatialConstraint.restrict,TorusBianchi.curvature,TorusCurvature.R,
    spatial (w _),TorusCauchy.curvature,e]

theorem regular (a : chartAt X t) : TorusSliceDiff.Regular (data a) := by
  obtain ⟨_,o,ht,u,b⟩ := id a
  constructor
  · intro z i
    simp only [metric a]
    exact (TorusPartial.along (metricSmooth u (p := (t,z)) ht) i.succ).differentiableAt
  intro j z i
  simp only [connection a]
  exact (TorusPartial.along (smoothA (TorusBianchi.region o u b)
    (p := (t,z)) ht j.succ) i.succ).differentiableAt

theorem second (a : chartAt X t) (z : Torus) :
    (data a).k z = TorusADMFlux.second (time X t z) (Γ X (t,z)) := by
  ext i j
  rw [← TorusInduced.extrinsic (regular a) z,connection a]
  rfl

end Gravity.ClockSlice
