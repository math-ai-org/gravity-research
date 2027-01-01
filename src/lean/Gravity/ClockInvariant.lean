module
public import Gravity.ClockTraceSlope

/-! Propagation for both canonical, translated readings on the
Hamiltonian lift. The initial assumption concerns just one slice. -/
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

open TorusCauchyLimit (coupling)
open TorusFromData (Evolution)
open TorusCoefficients (order)
open TorusDynamical (lift)
variable {g : ℝ} {n : ℕ} {D : Data} {s : ℝ}

def silent (h : 6 ≤ n) (B : ℝ) (Y : ℝ → Field) (t : ℝ) :=
  (∀ z f, HasDerivAt (fun r => ClockADM.sampled h B (Y r) t z f) 0 0) ∧
   ∀ z f, HasDerivAt (fun r => constraint (order h) B (lift B h (Y r) t) z f) 0 0

variable (h : 6 ≤ n) (hg : g ≠ 0) (adm : TorusCanonical.constraints (coupling g) D)
  (sol : Evolution (coupling g) D T X) (v : Tangent T (g^2) X Y u)
include hg adm sol v

theorem translated (ht : t ∈ T.closed) (c : JetContinuous Y t) :
    silent h (coupling g) Y t ↔ ClockWave.silent h g Y t := by
  obtain ⟨_,_,_,_,_,_,harmonic,_⟩ := ClockWave.background hg adm sol
  have nz := TorusCauchyLimit.nonzero hg
  unfold silent ClockWave.silent
  refine and_congr_right fun m => ?_
  have z₀ (z : Torus) (i : Index) : u i (t,z) = 0 := by
    have dc : HasDerivAt (fun r => C (Y r) (t,z))
        (fun i => u i (t,z)) 0 := hasDerivAt_pi.mpr (v.variation (t,z) ht).self_of_nhds
    have a : C (Y 0) (t,z) = 0 := by rw [v.origin];exact funext (harmonic (t,z) ht)
    exact congrFun ((ClockADM.variationIff h nz (v.charts t ht) z
      (v.continuous t ht z) dc a).mp (m z)) i
  refine forall_congr' fun z => ?_
  rw [← equivalence hg adm sol v ht z]
  refine forall_congr' fun f => ?_
  let U := fun r => constraint (order h) (coupling g) (lift (coupling g) h (Y r) t) z f
  let V := fun r => value (coupling g) (Y r) t z f
  have d : HasDerivAt (fun r => U r - V r) 0 0 := by
    apply (deltaFlat v harmonic ht z₀ c nz z f).congr_of_eventuallyEq
    filter_upwards [v.charts t ht] with r hr
    exact congrArg (· - V r) (liftConstraint h nz hr z f)
  constructor
  · intro e
    have l : HasDerivAt U 0 0 := e
    simpa only [sub_sub_cancel,sub_zero] using l.fun_sub d
  intro e
  have l : HasDerivAt V 0 0 := e
  simpa only [sub_add_cancel,add_zero] using d.fun_add l

theorem invariant (c : ∀ t ∈ T.closed, JetContinuous Y t)
    (hs : s ∈ T.closed) (ht : t ∈ T.closed)
    (start : silent h (coupling g) Y s) : silent h (coupling g) Y t :=
  (translated h hg adm sol v ht (c t ht)).mpr
    (ClockWave.propagation h hg adm sol v hs ht
      ((translated h hg adm sol v hs (c s hs)).mp start))

end Gravity.ClockSlice
