module
public import Gravity.ClockPhaseData

/-! Isolate the metric coefficients of the trace correction. Their
spatial derivatives only require the first spacetime jet. -/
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
open ClockWave (Tangent Harmonic)
open TorusSliceDiff (Diff)
open TorusRicci (clock)
open scoped ContDiff
variable {Y : ℝ → Field} {u : Index → Event → ℝ} {T : Slab} {κ : ℝ}

def factor (i : Index) (g : Mat) :=
  TorusADM.normal (TorusCotangent.shift g) i / (4*TorusADMOpen.lapse g)

def term (X : Field) (i : Index) (p : Event) := factor i (G X p) * clock X i p

theorem expand (X : Field) : correction X = fun p => ∑ i, term X i p := by
  funext p
  unfold correction
  rw [dotProduct,Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => div_mul_eq_mul_div _ _ _ |>.symm

theorem smoothFactor {g : Mat} {N β} (a : Split g N β) (i : Index) :
    ContDiffAt ℝ ∞ (factor i) g := by
  have h : ContDiffAt ℝ ∞ (fun y => TorusADM.normal (TorusCotangent.shift y) i) g := by
    cases i using Fin.cases with
    | zero => exact contDiffAt_const
    | succ j => exact (contDiffAt_pi.mp (TorusTranslationForm.smoothShift a.positive.isUnit) j).neg
  exact h.div (contDiffAt_const.mul (ClockADM.smoothLapse a))
    (by rw [ClockADM.readLapse a]; exact mul_ne_zero (by norm_num) a.lapse.ne')

theorem smoothTerm (a : chartAt X t) (z : Torus) (i : Index) : smooth (term X i) (t,z) := by
  obtain ⟨_,o,ht,h,b⟩ := id a
  exact TorusRules.mul ((metricSmooth h ht).comp (smoothFactor (split a z) i))
    (TorusStressBalance.clockSmooth (TorusBianchi.region o h b) ht i)

theorem spatialDiff (a : chartAt X t) : Diff (fun z => correction X (t,z)) := by
  intro z i
  rw [expand]
  exact (TorusPartial.along (TorusRules.sum (smoothTerm a z)) i.succ).differentiableAt

theorem termDerivative (a : chartAt X t) (z : Torus) (i j : Index) :
    diff j (term X i) (t,z) =
    fderiv ℝ (factor i) (G X (t,z)) (TorusJetDensity.tangent (J X (t,z)) j) * clock X i (t,z)
      + factor i (G X (t,z)) * diff j (clock X i) (t,z) := by
  obtain ⟨_,o,ht,h,b⟩ := id a
  have e := smoothFactor (split a z) i
  have r := metricSmooth h (p := (t,z)) ht
  unfold term
  rw [TorusRules.diffMul (r.comp e)
    (TorusStressBalance.clockSmooth (TorusBianchi.region o h b) ht i),
    TorusPartial.chain r (e.differentiableAt (by simp)),metricDiff h ht]
  rfl

theorem coeffContinuous (a : chartAt (Y 0) t) (z : Torus)
    (d : ContinuousAt (fun r => J (Y r) (t,z)) 0) (i j : Index) :
    ContinuousAt (fun r => fderiv ℝ (factor i) (G (Y r) (t,z))
      (TorusJetDensity.tangent (J (Y r) (t,z)) j)) 0 := by
  have e := smoothFactor (split a z) i
  have g : ContinuousAt (fun r => G (Y r) (t,z)) 0 := TorusJetSmooth.field.continuous.continuousAt.comp d
  have h : ContinuousAt (fun r => TorusJetDensity.tangent (J (Y r) (t,z)) j) 0 :=
    TorusJetDensity.unpack.continuous.continuousAt.comp (continuousAt_pi.mp d _)
  exact ((e.fderiv_right (m := ∞) (by simp)).continuousAt.comp
    (f := fun r => G (Y r) (t,z)) g).clm_apply h

end Gravity.ClockSlice
