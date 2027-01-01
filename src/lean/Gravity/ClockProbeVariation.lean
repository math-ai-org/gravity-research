module
public import Gravity.ClockProbeKernel
public import Gravity.ClockJointLimit

/-! Compare the two pulled-back observables with the same variation of
the physical phase point. The rate channel is a time derivative of the
clock channel, including the derivative of the transporting flow. -/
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
open ClockQuadratureTime (Curve)
open TorusDynamical (lift)
open TorusCoefficients (order)
variable {n : ℕ} {h : 6 ≤ n}

abbrev Channel := K × Bool × Index
abbrev Path (T : Slab) := Curve T.lo T.hi Phase

structure Variation (h : 6 ≤ n) (g : ℝ) (T : Slab) (X : Field) where
  family : ℝ → Field
  gauge : Index → Event → ℝ
  phase : ℝ → Phase
  tangent : ClockWave.Tangent T (g^2) X family gauge
  jet : ∀ t ∈ T.closed, ClockSlice.JetContinuous family t
  differential : ∀ t ∈ T.closed,
    HasDerivAt (fun r => lift (coupling g) h (family r) t) (phase t) 0

def Variation.base (v : Variation h g T X) := liftOp (lower n) (v.phase 0)

def Variation.dC (v : Variation h g T X) (t : ℝ) (j : K × Index) :=
  ∫ z, deriv (fun r => ClockSlice.constraint (order h) (coupling g)
    (lift (coupling g) h (v.family r) t) z (test j z)) 0 ∂volume48

def Variation.dG (v : Variation h g T X) (t : ℝ) (j : K × Index) :=
  ∫ z, deriv (fun r => ClockADM.sampled h (coupling g) (v.family r) t z (test j z)) 0 ∂volume48

theorem Variation.read (v : Variation h g T X) (hg : g ≠ 0)
    (adm : TorusCanonical.constraints (coupling g) D) (sol : Evolution (coupling g) D T X)
    (ht : t ∈ T.closed) (j : K × Index) :
    v.dG t j = response (coupling g) X v.gauge t j := by
  obtain ⟨_,_,_,_,_,_,harmonic,_⟩ := ClockWave.background hg adm sol
  apply integral_congr_ae
  filter_upwards with z
  obtain ⟨_,_,hr,_,b⟩ := (v.tangent.charts t ht).self_of_nhds
  have a : HasDerivAt (fun r => C (v.family r) (t,z)) (fun i => v.gauge i (t,z)) 0 :=
    hasDerivAt_pi.mpr (v.tangent.variation (t,z) ht).self_of_nhds
  have w : C (v.family 0) (t,z) = 0 := by rw [v.tangent.origin];exact funext (harmonic _ ht)
  have p : HasDerivAt (fun r => ClockADM.sampled h (coupling g) (v.family r) t z (test j z))
      (ClockADM.multiplier (coupling g) (spacetime (v.family 0) t z)
        (fun i => v.gauge i (t,z)) (test j z)) 0 :=
    (ClockADM.differential (b t hr z) (TorusTetrad.symmetry _)
      (v.tangent.continuous t ht z) a w _ _).congr_of_eventuallyEq
        ((v.tangent.charts t ht).mono fun _ hr => ClockADM.measure h
          (TorusCauchyLimit.nonzero hg) hr z _)
  exact p.deriv.trans (by rw [v.tangent.origin])

theorem Variation.zero (v : Variation h g T X)
    (a : ClockSlice.silent h (coupling g) v.family t) (j : K × Index) :
    v.dC t j = 0 ∧ v.dG t j = 0 := by
  constructor
  · simp only [dC,fun z => (a.2 z (test j z)).deriv,integral_zero]
  simp only [dG,fun z => (a.1 z (test j z)).deriv,integral_zero]

end Gravity.ClockProbe
