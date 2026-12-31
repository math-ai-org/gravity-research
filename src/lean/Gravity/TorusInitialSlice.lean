module
public import Gravity.TorusCauchy

/-! Compare only the position and first time derivative at the
initial time. All spatial connection terms are then determined. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusInitialSlice
open TorusCauchy TorusBianchi TorusCoordinateField TorusPartial
open TorusParseval (Torus)
open TorusSpacetime (Field)
open TorusCoordinates (Mat raw)
open HarmonicJets (Index Vec)
open scoped Matrix.Norms.Operator
open scoped Matrix

def Starts (D : Data) (X : Field) :=
  ∀ z, field X (0,z) = position D z ∧ diff 0 (field X) (0,z) = speed D z

variable {D : Data} {X : Field} {I : Set ℝ} (r : Starts D X)

theorem rawPosition (D : Data) (z : Torus) : raw (position D z) =
    (TorusCoordinates.entries (metric D z - TorusBasis.flat),D.φ z) := by
  apply TorusCoordinates.right
  intro i j
  simp only [TorusCoordinates.entries,Matrix.sub_apply,symmetry D z i j,TorusBasis.flatSym i j]

theorem rawSpeed (D : Data) (z : Torus) :
    raw (speed D z) = (TorusCoordinates.entries (first D z 0),gradient D z 0) :=
  TorusCoordinates.right (speedSym D z)

theorem spatial {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Event → E}
    {z : Torus} (h : smooth f (0,z)) (i : Fin 3) :
    diff i.succ f (0,z) = dx i (fun y => f (0,y)) z := diffAlong h _

include r

theorem metricValue (z : Torus) : G X (0,z) = metric D z := by
  change TorusBasis.flat + Matrix.of (raw (field X (0,z))).1 = _
  rw [(r z).1,rawPosition]
  exact add_sub_cancel _ _

theorem scalarValue (z : Torus) : scalar X (0,z) = D.φ z := by
  change (raw (field X (0,z))).2 = _
  rw [(r z).1,rawPosition]

variable (s : Region I X) (t : (0:ℝ) ∈ I)
include s t

theorem temporal (z : Torus) : J X (0,z) none = speed D z :=
  (fieldDiff s.h (p := (0,z)) t 0).symm.trans (r z).2

theorem derivative (z : Torus) : TorusJetDensity.tangent (J X (0,z)) = first D z := by
  funext i
  cases i using Fin.cases with
  | zero =>
    change Matrix.of (raw (J X (0,z) none)).1 = _
    rw [temporal r s t,rawSpeed]
    rfl
  | succ i =>
    rw [← metricDiff s.h (p := (0,z)) t,spatial (metricSmooth s.h t),first,
      TorusGaugeData.spatial]
    simp only [metricValue r,trial,Fin.cons_succ]

theorem scalarGradient (z : Torus) : w X (0,z) = gradient D z := by
  funext i
  cases i using Fin.cases with
  | zero =>
    change (raw (J X (0,z) none)).2 = _
    rw [temporal r s t,rawSpeed]
  | succ i =>
    rw [← scalarDiff s.h (p := (0,z)) t,spatial (TorusBalance.scalarSmooth s t)]
    simp only [scalarValue r,gradient,Fin.cons_succ]

theorem harmonic : TorusPropagation.harmonic X := by
  intro z i
  have u := s.chart (0,z) t
  have e : C X (0,z) =
      TorusGaugeData.clock (G X (0,z))⁻¹ (TorusJetDensity.tangent (J X (0,z))) :=
    (TorusConnection.gauge (TorusJetDensity.regular u) (TorusTetrad.symmetry _)
      (TorusJetDensity.sym _)).trans
      (TorusGaugeData.identify (TorusDensitized.unit (TorusJetDensity.regular u)) _)
  rw [metricValue r,derivative r s t,TorusCauchy.harmonic] at e
  exact congrFun e i

theorem connection (z : Torus) (i : Fin 3) : A X i.succ (0,z) = TorusCauchy.connection D i z := by
  change TorusConnection.gamma (G X (0,z)) (TorusJetDensity.tangent (J X (0,z))) i.succ = _
  rw [metricValue r,derivative r s t]; rfl

theorem curvature (z : Torus) :
    TorusSpatialConstraint.restrict (TorusBianchi.curvature X (0,z)) = TorusCauchy.curvature D z := by
  funext i j
  have a (i : Fin 3) := smoothA s (p := (0,z)) t i.succ
  simp only [TorusSpatialConstraint.restrict,TorusBianchi.curvature,TorusCurvature.R,
    spatial (a _),connection r s t,TorusCauchy.curvature]


theorem constraints {κ : ℝ} {N β} (a : TorusRecovery.SplitField I X N β)
    (h : TorusCauchy.constraints D κ) : TorusEinstein.constraints κ X (N 0) (β 0) := by
  apply TorusSpatialConstraint.sufficient s t (a _ t)
  intro z
  rw [metricValue r,curvature r s t,scalarGradient r s t]
  exact h z
end Gravity.TorusInitialSlice
