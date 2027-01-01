module
public import Gravity.ClockLambda

/-! Vary the normal Einstein–matter projections. Metric derivatives
multiplying a background residual drop out before imposing constraints
on the variation. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockWave
open HarmonicJets (Index Vec Two)
open TorusSpacetime (Field)
open TorusParseval (Torus)
open TorusPartial TorusRicci TorusCarrier TorusEinstein TorusRecovery
open TorusBianchi TorusCoordinateField TorusUniform Set Filter Topology
variable {X : Field} {I : Set ℝ} {T : Slab} {N : ℝ → Torus → ℝ}
  {β : ℝ → Torus → TorusADM.Shift} {u : Index → Event → ℝ}
open TorusBalance TorusStressBalance TorusConstraintWave TorusRules TorusCurvature
variable {p : Event} {κ : ℝ}
open TorusRegularPath (SpaceTime)
open scoped ContDiff
variable {A : ℝ → Field}
open TorusCauchyLimit (coupling calibration)
open TorusFromData (Evolution)
open TorusADMOpen (time drift)
variable {g : ℝ} {d : TorusCauchy.Data} {s t : ℝ}
open scoped Matrix.Norms.Operator Matrix
open TorusCoordinates (Mat)
open TorusDensitized (entry)
open TorusRecovery (spacetime)
open TorusEinstein (residual trace)
open ClockADM (variationZero chartAt)

def project (Y : Mat) (R : Two) :=
  projection (normal (TorusADMOpen.lapse Y) (TorusCotangent.shift Y)) (reverse Y R)

def projected (κ : ℝ) (X : Field) (p : Event) :=
  project (G X p) (residual κ X p)

theorem projectDerivative {Y : ℝ → Mat} {R : ℝ → Two} {D : Two}
    (cont : ContinuousAt Y 0) (sym : TorusPivot.Symmetric (Y 0))
    {n b} (split : TorusADM.Split (Y 0) n b)
    (z : ∀ i j, R 0 i j = 0)
    (d : ∀ i j, HasDerivAt (fun r => R r i j) (D i j) 0) (j : Index) :
    HasDerivAt (fun r => project (Y r) (R r) j) (project (Y 0) D j) 0 := by
  have inv := (TorusDensitized.smoothInv (TorusADM.invertible split sym)).continuousAt.comp cont
  have tr : HasDerivAt (fun r => trace (Y r)⁻¹ (R r)) (trace (Y 0)⁻¹ D) 0 :=
    HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun k _ =>
      variationZero ((entry i k).continuous.continuousAt.comp inv) (d i k) (z i k)
  have dz : trace (Y 0)⁻¹ (R 0) = 0 := by simp [TorusEinstein.trace,z]
  have rev (i : Index) : HasDerivAt (fun r => reverse (Y r) (R r) i j)
      (reverse (Y 0) D i j) 0 :=
    (d i j).sub ((variationZero ((entry i j).continuous.continuousAt.comp cont) tr dz).div_const 2)
  have u (i : Index) : ContinuousAt
      (fun r => normal (TorusADMOpen.lapse (Y r)) (TorusCotangent.shift (Y r)) i) 0 := by
    have l := ((ClockADM.smoothLapse split).continuousAt.comp cont).inv₀
      (by simp only [Function.comp_apply,ClockADM.readLapse split];exact split.lapse.ne')
    have k := (TorusTranslationForm.smoothShift split.positive.isUnit).continuousAt.comp cont
    cases i using Fin.cases with
    | zero => exact l.mul continuousAt_const
    | succ j => exact l.mul (continuousAt_pi.mp k j).neg
  exact HasDerivAt.fun_sum (u := Finset.univ) fun i _ => variationZero (u i) (rev i) (by simp [reverse,z,dz])

theorem residualFactor (κ : ℝ) (X : Field) (p : Event) (i j : Index) :
    residual κ X p i j = tensor κ X i j p / 2 := by
  unfold TorusEinstein.residual tensor combine ricComponent square gradient
  ring

theorem projectedDerivative (l : Linearized T κ X A u) (h : Harmonic T X)
    (ht : t ∈ T.closed) (z : Torus)
    (a : chartAt X t) (c : ContinuousAt (fun r => G (A r) (t,z)) 0)
    (eq : ∀ i j, tensor κ X i j (t,z) = 0) (j : Index) :
    HasDerivAt (fun r => projected κ (A r) (t,z) j)
      (constraint X (time X) (drift X) u t z j) 0 := by
  obtain ⟨I,_,m,_,b⟩ := a
  have start (i j : Index) : residual κ (A 0) (t,z) i j = 0 := by
    rw [l.origin,residualFactor,eq,zero_div]
  have der (i j : Index) : HasDerivAt (fun r => residual κ (A r) (t,z) i j)
      (correction u (t,z) i j) 0 := by
    simp only [residualFactor,correction]
    rw [add_comm]
    exact (derivative l h (p := (t,z)) ht i j).div_const 2
  have sp := b t m z
  rw [← l.origin] at sp
  have e := projectDerivative c (TorusTetrad.symmetry _) sp start der j
  rw [l.origin] at e
  exact e

end Gravity.ClockWave
