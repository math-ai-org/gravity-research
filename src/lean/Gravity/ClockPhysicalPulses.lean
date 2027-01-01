module
public import Gravity.ClockForwardLimit
public import Gravity.ClockInterval

/-! Quantization of the actual filtered ADM and clock pulses, for
any finite list at each cutoff. The two lists can grow independently.
ClockLocalPulses derives the transport hypotheses below from
untransported vectors and smooth solutions of the variational equation. -/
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
variable {g : ℝ} {n : ℕ} {T : Slab} {X : Field}
  {κ : ℕ → Type} [∀ m, Fintype (κ m)] [∀ m, DecidableEq (κ m)]

open HarmonicJets (Index)
open ClockProbe (Variation)

theorem physicalPulses (wide : T.lo < T.hi) (hg : g ≠ 0) (h : 6 ≤ 2*n)
    (d : Data) (adm : TorusCanonical.constraints (coupling g) d)
    (sol : Evolution (coupling g) d T X) :
    letI := TorusSpinAxes.setup hg
    let B := coupling g
    let D := device (2*n) (TorusConcrete.model B h)
    let init := fun m => project (2*n) m (TorusPreparation.initial B h d)
    let A := ClockLocal.sources h (TorusConcrete.model B h) (TorusCauchyLimit.nonzero hg)
    ∀ (e : ∀ m, κ m ↪ ClockProbe.Channel),
    let L := fun m => dynamics (D m) (A m) (e m)
    (∀ Z : ∀ m, ℝ → Modes m, (∀ m, Z m 0 = init m) →
      FiniteFlow (2*n) (TorusConcrete.model B h) Z T →
      TorusRealization.Spectral (2*n) (TorusDynamical.lift B h X) Z T →
      let good := ClockLocal.forward (TorusConcrete.model B h) Z
      ∃ (y : ClockProbe.Channel → ClockProbe.Path T) (w : Mode × Index → ClockProbe.Path T),
        Estimates A Z T y ∧ Clocks A Z T w ∧
        (∀ i t, t ∈ T.closed → ∃ v : Variation h g T X, good v ∧ v.base = (y i).val t) ∧
        ∀ j t, t ∈ T.closed → ∃ v : Variation h g T X, good v ∧ v.base = (w j).val t ∧
          ClockProbe.generated v t j) →
    ∃ u : ∀ m, ClockPackets.Family (Spin m),
      (∀ m, ClockBoson.prepared (run D A e L init m) (u m)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ᶠ J in atTop, ∀ t ∈ T.closed,
        dist (observed D (run D A e L init) h u m J t) (X t) < ε ∧
        ∀ r ∈ ball (κ m), 4 * ClockBoson.signal (run D A e L init m) (u m) J t r ^ 2 < ε := by
  let inst := TorusSpinAxes.setup hg
  intro B D init A e L limits
  apply onInterval wide hg h d adm sol A e
  intro Z start flow spec
  obtain ⟨y,w,est,clock,ev,ins⟩ := limits Z start flow spec
  exact ⟨_,y,w,est,clock,ClockLocal.tests h hg sol flow spec,ev,ins⟩

end Gravity.ClockExperiment
