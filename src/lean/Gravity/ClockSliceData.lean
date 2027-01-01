module
public import Gravity.ClockLambda

/-! Extract the geometric Cauchy data of any smooth nearby field,
without imposing harmonicity or using the Einstein equations. -/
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

theorem split (a : chartAt X t) (z : Torus) : Split (G X (t,z)) (time X t z) (drift X t z) := by
  obtain ⟨_,_,ht,_,b⟩ := a
  exact b _ ht z

def empty (a : chartAt X t) : Data where
  q z := space (G X (t,z))
  k _ := 0
  φ z := scalar X (t,z)
  π _ := 0
  N := time X t
  β := drift X t
  positive z := (split a z).positive
  lapse z := (split a z).lapse
  symmetric _ _ _ := rfl

def volume (X : Field) (t : ℝ) (z : Torus) := Real.sqrt (space (G X (t,z))).det

def scalarMomentum (X : Field) (t : ℝ) (z : Torus) :=
  volume X t z / time X t z * (w X (t,z) 0 -
    drift X t z ⬝ᵥ fun i : Fin 3 => w X (t,z) i.succ)

def spatialSpeed (X : Field) (t : ℝ) (z : Torus) :=
  space (TorusJetDensity.tangent (J X (t,z)) 0)

def data (a : chartAt X t) : Data := { empty a with
  π := scalarMomentum X t
  k z := Matrix.of fun i j =>
    (spatialSpeed X t z i j - lie (empty a) z i j) / (2*time X t z)
  symmetric z i j := by
    have h := TorusCauchy.velocitySym (empty a) z i j
    have e : lie (empty a) z i j = lie (empty a) z j i := by
      simpa [TorusCauchy.velocity,show (empty a).k z = 0 from rfl] using h
    have b : spatialSpeed X t z i j = spatialSpeed X t z j i :=
      TorusJetDensity.sym _ _ _ _
    rw [Matrix.of_apply,Matrix.of_apply,e,b] }

theorem metric (a : chartAt X t) (z : Torus) : TorusCauchy.metric (data a) z = G X (t,z) :=
  ClockADM.same (split a z) (TorusTetrad.symmetry _)

theorem spatial {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Event → E}
    {z : Torus} (h : smooth f (t,z)) (i : Fin 3) :
    diff i.succ f (t,z) = dx i (fun y => f (t,y)) z := diffAlong h _

theorem gradient (a : chartAt X t) (z : Torus) :
    TorusCauchy.gradient (data a) z = w X (t,z) := by
  obtain ⟨I,o,ht,v,b⟩ := id a
  have r := TorusBianchi.region o v b
  have e : (fun i => dx i (data a).φ z) = fun i : Fin 3 => w X (t,z) i.succ := by
    funext i
    rw [← TorusCoordinateField.scalarDiff v (p := (t,z)) ht,spatial (TorusBalance.scalarSmooth r ht)]
    rfl
  funext i
  rw [TorusCauchy.gradient,e]
  cases i using Fin.cases with
  | zero =>
    change time X t z * scalarMomentum X t z / volume X t z +
      drift X t z ⬝ᵥ (fun j : Fin 3 => w X (t,z) j.succ) = _
    have p := (split a z).lapse
    have q : 0 < volume X t z := Real.sqrt_pos.mpr (split a z).positive.det_pos
    rw [scalarMomentum]
    field_simp
    ring
  | succ i => rfl

end Gravity.ClockSlice
