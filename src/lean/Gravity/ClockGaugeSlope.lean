module
public import Gravity.ClockGaugeOffset

/-! If the clock variation vanishes along a slice, its spatial
derivatives vanish on that same slice, including at slab endpoints. -/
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

def Flat (f : ℝ → ℝ) := f 0 = 0 ∧ HasDerivAt f 0 0

theorem Flat.mul {f g : ℝ → ℝ} (h : Flat g) (c : ContinuousAt f 0) :
    Flat (fun r => f r * g r) :=
  ⟨by simp [h.1],by simpa only [mul_zero] using ClockADM.variationZero c h.2 h.1⟩

theorem Flat.add {f g : ℝ → ℝ} (h : Flat f) (k : Flat g) :
    Flat (fun r => f r + g r) :=
  ⟨by simp [h.1,k.1],by simpa only [add_zero] using h.2.fun_add k.2⟩

theorem flatSum {f : Index → ℝ → ℝ} (h : ∀ i, Flat (f i)) :
    Flat (fun r => ∑ i, f i r) :=
  ⟨by simp [fun i => (h i).1],by simpa only [Finset.sum_const_zero] using HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (h i).2)⟩

def JetContinuous (Y : ℝ → Field) (t : ℝ) :=
  ∀ z, ContinuousAt (fun r => J (Y r) (t,z)) 0

variable (v : Tangent T κ X Y u) (g : Harmonic T X) (ht : t ∈ T.closed)
  (z₀ : ∀ z i, u i (t,z) = 0)

include v g ht z₀

theorem clockFlat (z : Torus) (i : Index) :
    Flat (fun r => clock (Y r) i (t,z)) := by
  have d := (v.variation (t,z) ht).self_of_nhds i
  rw [z₀] at d
  exact ⟨by dsimp only;rw [v.origin];exact g _ ht i,d⟩

theorem clockDiffFlat (z : Torus) (i : Index) (j : Fin 3) :
    Flat (fun r => diff j.succ (clock (Y r) i) (t,z)) := by
  obtain ⟨_,o,ht',h,b⟩ := (v.charts t ht).self_of_nhds
  have zero {w : Event → ℝ} (s : smooth w (t,z)) (a : ∀ y, w (t,y) = 0) :
      diff j.succ w (t,z) = 0 := by
    rw [spatial s,dx]
    simp [a]
  have d := ClockWave.exchange (v.gauge (t,z) ht i)
    ((v.variation (t,z) ht).mono fun _ l => l i) j.succ
  obtain ⟨V,_,sub,r⟩ := v.smooth
  rw [zero ((r _ (sub ht) i).smooth z) (fun y => z₀ y i)] at d
  exact ⟨zero (TorusStressBalance.clockSmooth (TorusBianchi.region o h b) ht' i)
    (fun y => (clockFlat v g ht z₀ y i).1),d⟩

theorem termFlat (z : Torus) (i : Index) : Flat (fun r => term (Y r) i (t,z)) := by
  have e := smoothFactor (split (v.charts t ht).self_of_nhds z) i
  exact (clockFlat v g ht z₀ z i).mul (e.continuousAt.comp
    (f := fun r => G (Y r) (t,z)) (v.continuous t ht z))

theorem termDiffFlat (c : JetContinuous Y t) (z : Torus) (i : Index) (j : Fin 3) :
    Flat (fun r => diff j.succ (term (Y r) i) (t,z)) := by
  have a := (v.charts t ht).self_of_nhds
  have e := smoothFactor (split a z) i
  have d := (clockFlat v g ht z₀ z i).mul (coeffContinuous a z (c z) i j.succ)
  have w := (clockDiffFlat v g ht z₀ z i j).mul (e.continuousAt.comp
    (f := fun r => G (Y r) (t,z)) (v.continuous t ht z))
  refine ⟨?_,(d.add w).2.congr_of_eventuallyEq
    ((v.charts t ht).mono fun r hr => termDerivative hr z i j.succ)⟩
  dsimp only
  rw [termDerivative a]
  exact (d.add w).1

theorem correctionFlat (z : Torus) : Flat (fun r => correction (Y r) (t,z)) := by
  simp only [expand]
  exact flatSum (fun i => termFlat v g ht z₀ z i)

theorem correctionDiffFlat (c : JetContinuous Y t) (z : Torus) (j : Fin 3) :
    Flat (fun r => dx j (fun y => correction (Y r) (t,y)) z) := by
  have e (r : ℝ) (a : chartAt (Y r) t) :
      dx j (fun y => correction (Y r) (t,y)) z =
        ∑ i, diff j.succ (term (Y r) i) (t,z) := by
    rw [expand,← spatial (TorusRules.sum (smoothTerm a z)),TorusRules.diffSum (smoothTerm a z)]
  have h := flatSum fun i => termDiffFlat v g ht z₀ c z i j
  exact ⟨(e _ (v.charts t ht).self_of_nhds).trans h.1,
    h.2.congr_of_eventuallyEq ((v.charts t ht).mono e)⟩

end Gravity.ClockSlice
