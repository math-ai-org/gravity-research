module
public import Gravity.ClockReconstruct
public import Gravity.ClockSmoothPulses

/-! All-time suppression for any cutoff-dependent finite set of
normalized spatial channels. The only input solution is the nonlinear
background. The variations and the clock insertion are constructed. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockExperiment
open SpinRows SpinWave SpinFourier SpinChart SpinRealization
open ClockDecode ClockQuadratureTime ClockHamilton ClockPhaseSpace ClockCutoff
open TorusModes TorusScheme TorusLimit TorusLegendre TorusDynamical
open Set Filter Topology
open scoped ComplexInnerProductSpace ComplexConjugate
open TorusCauchyLimit (coupling)
open TorusSpacetime (Field)
open TorusCauchy (Data)
open TorusFromData (Evolution)
open TorusEmbedding (project)
open HarmonicJets (Index)
open ClockProbe (Variation Channel)
open TorusTail (smoother)
variable {g : ℝ} {n : ℕ} {T : Slab} {X : Field}
  {κ : ℕ → Type} [∀ m, Fintype (κ m)] [∀ m, DecidableEq (κ m)]

theorem jointPulses (wide : T.lo < T.hi) (hg : g ≠ 0) (h : 6 ≤ 2*n)
    (d : Data) (adm : TorusCanonical.constraints (coupling g) d)
    (sol : Evolution (coupling g) d T X) :
    letI := TorusSpinAxes.setup hg
    let B := coupling g
    let C := TorusConcrete.model B h
    let D := device (2*n) C
    let init := fun m => project (2*n) m (TorusPreparation.initial B h d)
    let A := ClockLocal.sources h C (TorusCauchyLimit.nonzero hg)
    ∀ (e : ∀ m, κ m ↪ Channel),
    let L := fun m => dynamics (D m) (A m) (e m)
    ∃ u : ∀ m, ClockPackets.Family (Spin m),
      (∀ m, ClockBoson.prepared (run D A e L init m) (u m)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ᶠ J in atTop, ∀ t ∈ T.closed,
        dist (observed D (run D A e L init) h u m J t) (X t) < ε ∧
        ∀ r ∈ ball (κ m), 4 * ClockBoson.signal (run D A e L init m) (u m) J t r ^ 2 < ε := by
  let inst := TorusSpinAxes.setup hg
  intro B C D init A e
  refine smoothPulses wide hg h d adm sol ?_ ?_ e
  · intro t ht x hx
    exact ClockSpatial.reconstruct (profile := TorusCalibration.profile g) h hg sol ht hx
  intro j t ht
  obtain ⟨v,w,b⟩ := ClockSpatial.reconstruct (profile := TorusCalibration.profile g)
    h hg sol ht (ClockApprox.smoothClock h wide sol j ht)
  refine ⟨v,w,b,Or.inr ?_⟩
  intro W
  rw [b]
  exact ClockSource.gaugeLaw h sol ht 1 j.1 j.2 W

end Gravity.ClockExperiment
