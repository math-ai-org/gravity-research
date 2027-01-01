module
public import Gravity.ClockGaugeSlope

/-! Vanishing first variation of the trace term in the energy and in
the divergence of the spatial momentum. -/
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

open TorusSpatialDerivative (rows tr)
open TorusCanonical (H Hi)

def expansion (X : Field) (t : ℝ) (z : Torus) :=
  ((space (G X (t,z)))⁻¹ * TorusADMFlux.second (time X t z) (Γ X (t,z))).trace

theorem continuousVolume (c : JetContinuous Y t) (z : Torus) :
    ContinuousAt (fun r => volume (Y r) t z) 0 := by
  have d : ContinuousAt (fun r => G (Y r) (t,z)) 0 :=
    TorusJetSmooth.field.continuous.continuousAt.comp (c z)
  have h := TorusTranslationForm.smoothSpace.continuous.continuousAt.comp d
  have m : Continuous (fun q : Spatial => q.det) := by
    simp only [Matrix.det_apply']
    fun_prop
  exact Real.continuous_sqrt.continuousAt.comp (m.continuousAt.comp h)

theorem continuousExpansion (a : chartAt (Y 0) t) (c : JetContinuous Y t) (z : Torus) :
    ContinuousAt (fun r => expansion (Y r) t z) 0 := by
  have sp := split a z
  have d : ContinuousAt (fun r => G (Y r) (t,z)) 0 :=
    TorusJetSmooth.field.continuous.continuousAt.comp (c z)
  have h := TorusTranslationForm.smoothSpace.continuous.continuousAt.comp d
  have l : ContinuousAt (fun r => time (Y r) t z) 0 :=
    (ClockADM.smoothLapse sp).continuousAt.comp (f := fun r => G (Y r) (t,z)) d
  have w : ContinuousAt (fun r => Γ (Y r) (t,z)) 0 :=
    (TorusJetSmooth.christoffel (TorusADM.chart sp)).continuousAt.comp
      (f := fun r => J (Y r) (t,z)) (c z)
  have u : ContinuousAt (fun r => fun i : Fin 3 => Γ (Y r) (t,z) i.succ) 0 :=
    continuousAt_pi.mpr fun i => continuousAt_pi.mp w i.succ
  have k : ContinuousAt (fun r => TorusADMFlux.second (time (Y r) t z) (Γ (Y r) (t,z))) 0 :=
    l.smul (rows.continuous.continuousAt.comp u)
  have v := (GraphRank.smoothInv sp.positive.isUnit).continuousAt.comp
    (f := fun r => space (G (Y r) (t,z))) h
  exact tr.continuous.continuousAt.comp (v.mul k)

theorem delta (a : chartAt X t) {B : ℝ} (nz : B ≠ 0) (z : Torus) (f : Vec) :
    measured B X t z f - value B X t z f =
      f 0 * (volume X t z * B * (-4 * expansion X t z - 6 * correction X (t,z)) *
        correction X (t,z)) +
      ∑ i : Fin 3, f i.succ * (4 * B * volume X t z * dx i (fun y => correction X (t,y)) z) := by
  have e : (TorusGauss.shape (data a) z).trace = expansion X t z := by
    rw [TorusGauss.shape,second a];rfl
  rw [measured,dite_eq_left a,value,dite_eq_left a,pulse,pulse,canonical,energyAdd nz,e]
  simp only [momentumAdd (regular a) B (spatialDiff a),mul_add,Finset.sum_add_distrib,
    show TorusSliceMatter.volume (data a) z = volume X t z from rfl]
  ring

theorem deltaFlat (v : Tangent T κ X Y u) (g : Harmonic T X) (ht : t ∈ T.closed)
    (z₀ : ∀ z i, u i (t,z) = 0) (c : JetContinuous Y t) {B : ℝ} (nz : B ≠ 0)
    (z : Torus) (f : Vec) :
    HasDerivAt (fun r => measured B (Y r) t z f - value B (Y r) t z f) 0 0 := by
  have a := (v.charts t ht).self_of_nhds
  have d := correctionFlat v g ht z₀ z
  have x := continuousVolume c z
  have y := continuousExpansion a c z
  have b := (d.mul ((x.mul (continuousAt_const (y := B))).mul
    (((continuousAt_const (y := -4)).mul y).sub ((continuousAt_const (y := 6)).mul d.2.continuousAt)))).mul
      (continuousAt_const (y := f 0))
  have j (i : Fin 3) := ((correctionDiffFlat v g ht z₀ c z i).mul
    ((continuousAt_const (y := 4*B)).mul x)).mul (continuousAt_const (y := f i.succ))
  have e := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (j i).2
  simp only [Finset.sum_const_zero] at e
  have m := b.2.fun_add e
  rw [add_zero] at m
  exact m.congr_of_eventuallyEq ((v.charts t ht).mono fun _ hr => delta hr nz z f)

end Gravity.ClockSlice
