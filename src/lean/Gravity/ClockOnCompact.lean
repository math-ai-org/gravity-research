module
public import Gravity.ClockQuantumLimit

/-! The field equation is tested only on the observation interval,
including when it consists of the initial slice alone. -/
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

theorem onCompact (hg : g ≠ 0) (h : 6 ≤ 2*n) (d : Data)
    (adm : TorusCanonical.constraints (coupling g) d)
    {I : Set ℝ} (o : IsOpen I) (sub : T.closed ⊆ I)
    (sm : TorusPointwise.Smooth I X) {N β} (reg : TorusRecovery.SplitField T.closed X N β)
    (start : TorusInitialSlice.Starts d X)
    (eq : ∀ t ∈ T.closed, TorusFirstVariation.equation (coupling g) X t) :
    letI := TorusSpinAxes.setup hg
    let B := coupling g
    let D := device (2*n) (TorusConcrete.model B h)
    let init := fun m => project (2*n) m (TorusPreparation.initial B h d)
    let W := ClockBall.experiment h (TorusCauchyLimit.nonzero hg) D init
    ∃ u : ∀ m, ClockPackets.Family (Spin m),
      (∀ m, ClockBoson.prepared (W m) (u m)) ∧
      (∀ m J t, ‖ClockDecode.evolved (W m) (u m) J t‖ = 1) ∧
      ∀ r : ℕ, ∃ Y : ℝ → Phase,
        (∀ t ∈ T.closed, smoother r (Y t) = smoother (2*n) (lift B h X t)) ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ᶠ J in atTop, ∀ t ∈ T.closed,
        ‖TorusEmbedding.embed r m (ClockDecode.decode (D m) (W m) (u m) J t) - Y t‖ < ε ∧
        dist (observed D W h u m J t) (X t) < ε ∧
        ∀ p ∈ ClockBall.unitBall, information (W m) (u m) J t p < ε :=
  quantumLimit hg h d adm ⟨I,N,β,o,sub,sm,reg,start,eq⟩

end Gravity.ClockExperiment
