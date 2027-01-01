module
public import Gravity.ClockLocalPulses
public import Gravity.ClockSmoothInsertion

/-! Reduction to the Cauchy problem for smooth linearized spacetime
fields and the identification of the vertical clock variation. -/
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

theorem smoothPulses (wide : T.lo < T.hi) (hg : g ≠ 0) (h : 6 ≤ 2*n)
    (d : Data) (adm : TorusCanonical.constraints (coupling g) d)
    (sol : Evolution (coupling g) d T X) :
    letI := TorusSpinAxes.setup hg
    let B := coupling g
    let C := TorusConcrete.model B h
    let D := device (2*n) C
    let init := fun m => project (2*n) m (TorusPreparation.initial B h d)
    let A := ClockLocal.sources h C (TorusCauchyLimit.nonzero hg)
    let U := TorusDynamical.lift B h X
    let tangent := fun v : Variation h g T X => ClockTangent.Weak (2*n) C T U v.phase
    (∀ t ∈ T.closed, ∀ x, ClockApprox.RegularSeed x →
      ∃ v : Variation h g T X, tangent v ∧ smoother (2*n) (v.phase t) = x) →
    (∀ j t, t ∈ T.closed → ∃ v : Variation h g T X, tangent v ∧
      smoother (2*n) (v.phase t) = ClockApprox.vertical h U B j t ∧ ClockProbe.generated v t j) →
    ∀ (e : ∀ m, κ m ↪ Channel),
    let L := fun m => dynamics (D m) (A m) (e m)
    ∃ u : ∀ m, ClockPackets.Family (Spin m),
      (∀ m, ClockBoson.prepared (run D A e L init m) (u m)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ᶠ J in atTop, ∀ t ∈ T.closed,
        dist (observed D (run D A e L init) h u m J t) (X t) < ε ∧
        ∀ r ∈ ball (κ m), 4 * ClockBoson.signal (run D A e L init m) (u m) J t r ^ 2 < ε := by
  let inst := TorusSpinAxes.setup hg
  intro B C D init A U tangent solve identify
  have nz := TorusCauchyLimit.nonzero hg
  obtain ⟨L,u,loc⟩ := ClockApprox.fromSolution wide h nz sol
  apply localPulses wide hg h d adm sol (ClockApprox.inserted h U B L)
    (ClockApprox.rateAt h U B L) (ClockApprox.vertical h U B)
  · exact fun Z _ => loc Z
  · exact fun i t ht => solve t ht _ (ClockApprox.smoothPulse h wide nz sol u i ht)
  exact identify
end Gravity.ClockExperiment
