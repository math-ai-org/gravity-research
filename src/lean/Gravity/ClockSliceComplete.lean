module
public import Gravity.ClockRetime

/-! The fixed Cauchy prescription agrees with every harmonic slice of
the original solution. No initial lapse or shift velocities are free. -/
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
open TorusCauchy (position speed first)
open TorusInitialSlice (rawPosition rawSpeed)
open TorusCoordinates (raw)
open TorusJetDensity (tangent)
variable {D : Data}

variable (a : chartAt X t)

theorem completeJet (z : Torus) (h : C X (t,z) = 0) :
    tangent (J X (t,z)) = first (data a) z := by
  let p : Event := (t,z)
  let U := tangent (J X p)
  let f : Vec := Fin.cons (U 0 0 0 / 2) (fun i : Fin 3 => U 0 0 i.succ)
  let Z := TorusCauchy.trial (data a) z
  have e : U = Z + TorusGaugeData.adjust f := by
    funext i
    cases i using Fin.cases with
    | succ i =>
      change tangent (J X (t,z)) i.succ = _
      rw [← spatialJet a]; simp [Z,first,TorusGaugeData.spatial,TorusGaugeData.adjust]
    | zero =>
      ext j k
      have l (i j : Fin 3) : U 0 i.succ j.succ = TorusCauchy.velocity (data a) z i j := by
        change tangent (J X (t,z)) 0 i.succ j.succ = _
        rw [← timeJet a,TorusCauchy.fixed]
        rfl
      have sy : ∀ i, U 0 i 0 = U 0 0 i := fun i => TorusJetDensity.sym _ _ _ _
      cases j using Fin.cases <;> cases k using Fin.cases <;>
        simp [Z,TorusCauchy.trial,TorusCauchy.block,TorusGaugeData.adjust,TorusGaugeData.row,f,l,sy]
  have m := split a z
  have sy : TorusPivot.Symmetric (G X p) := TorusTetrad.symmetry _
  have d := TorusCotangent.negative m sy
  have k : C X p = TorusGaugeData.clock (G X p)⁻¹ U :=
    (TorusConnection.gauge d sy (TorusJetDensity.sym _)).trans
      (TorusGaugeData.identify (TorusDensitized.unit d) _)
  have b : (G X p)⁻¹ 0 0 ≠ 0 := by
    rw [TorusADM.inverseTime m sy,TorusADM.normal,Fin.cons_zero]
    exact div_ne_zero (by norm_num) (pow_ne_zero _ m.lapse.ne')
  have l := k.symm.trans h
  rw [e] at l
  change U = _
  rw [first,metric a,e,(TorusGaugeData.unique b Z f).mp l]
  rfl

theorem completed (harmonic : ∀ z, C X (t,z) = 0) : Starts (data a) X t := by
  obtain ⟨_,_,ht,v,_⟩ := id a
  intro z
  constructor
  · rw [position,metric a]
    have e : G X (t,z) - TorusBasis.flat = Matrix.of (raw (field X (t,z))).1 :=
      add_sub_cancel_left _ _
    rw [e]
    exact (TorusCoordinates.left _).symm
  rw [fieldDiff v ht,speed,← completeJet a z (harmonic z),gradient a]
  exact (TorusCoordinates.left _).symm

end Gravity.ClockSlice
