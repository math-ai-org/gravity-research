module
public import Gravity.ClockProbeDensity
public import Gravity.ClockSliceComplete

/-! A zero clock response over a time interval also kills its normal
derivative at both endpoints. The normal projection identity then
annihilates the translated ADM constraint. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockProbe
open TorusParseval (K Torus volume48)
open TorusModes
open HarmonicJets (Vec Index)
open MeasureTheory Filter Set Topology
open scoped Matrix.Norms.Operator Matrix
open TorusPartial TorusCoordinateField
open TorusCauchyLimit (coupling)
open TorusSpacetime (Field)
open TorusFromData (Evolution)
open TorusCauchy (Data)
open TorusRecovery (spacetime)
open ClockADM (row along multiplier)
variable {g B s t : ℝ} {D : Data} {T : Slab} {X : Field}
  {Y : ℝ → Field} {u : Index → Event → ℝ}

theorem stationary {f : ℝ → ℝ} {a : ℝ} (wide : T.lo < T.hi) (ht : t ∈ T.closed)
    (d : HasDerivAt f a t) (e : ∀ r ∈ T.closed, f r = 0) : a = 0 := by
  have k : HasDerivWithinAt f 0 T.closed t :=
    (hasDerivAt_const t (0:ℝ)).hasDerivWithinAt.congr e (e t ht)
  exact (d.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc wide t ht)).symm.trans
    (k.derivWithin (uniqueDiffOn_Icc wide t ht))

theorem derivatives (wide : T.lo < T.hi) (ht : t ∈ T.closed)
    (sm : ∀ i, TorusUniform.At (u i) t)
    (e : ∀ r ∈ T.closed, ∀ z i, u i (r,z) = 0)
    (z : Torus) (i j : Index) : diff j (u i) (t,z) = 0 := by
  cases j using Fin.cases with
  | zero =>
    exact stationary (f := fun r => u i (r,z)) wide ht
      (TorusPartial.along ((sm i).smooth z) 0) (fun r hr => e r hr z i)
  | succ j =>
    rw [diffAlong ((sm i).smooth z)]
    have l : (fun r => u i (line (t,z) j.succ r)) = fun _ => 0 := funext fun _ => e t ht _ i
    simp [l]

variable {n : ℕ} (h : 6 ≤ n) (hg : g ≠ 0) (adm : TorusCanonical.constraints (coupling g) D)
    (sol : Evolution (coupling g) D T X) (v : ClockWave.Tangent T (g^2) X Y u)

include hg adm sol v in
theorem annihilates (wide : T.lo < T.hi)
    (e : ∀ r ∈ T.closed, ∀ j, response (coupling g) X u r j = 0)
    (ht : t ∈ T.closed) (c : ClockSlice.JetContinuous Y t) :
    ClockSlice.silent h (coupling g) Y t := by
  obtain ⟨J,o,m,w,b,_⟩ := ClockWave.background hg adm sol
  obtain ⟨_,_,sub,sm⟩ := v.smooth
  have zero (r : ℝ) (hr : r ∈ T.closed) := reconstruct
    (X := X) (t := r) (u := u) ⟨J,o,m hr,w,b⟩ (TorusCauchyLimit.nonzero hg)
    (sm _ (sub hr)) (e r hr)
  rw [ClockSlice.translated h hg adm sol v ht c,ClockWave.identify h hg adm sol v ht]
  refine ⟨zero t ht,fun z i => ?_⟩
  have d := derivatives wide ht (sm _ (sub ht)) zero z
  simp [ClockWave.constraint,ClockWave.correction,TorusEinstein.projection,
    TorusEinstein.reverse,TorusEinstein.trace,d]

end Gravity.ClockProbe
