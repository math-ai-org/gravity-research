module
public import Gravity.ClockPhysicalPulses
public import Gravity.ClockTangentIdentification

/-! Joint suppression reduced to untransported sources and the
unfiltered initial-value problem for the linearized equations. -/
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

theorem localPulses (wide : T.lo < T.hi) (hg : g ≠ 0) (h : 6 ≤ 2*n)
    (d : Data) (adm : TorusCanonical.constraints (coupling g) d)
    (sol : Evolution (coupling g) d T X)
    (Y R : Channel → ℝ → Phase) (G : Mode × Index → ℝ → Phase) :
    letI := TorusSpinAxes.setup hg
    let B := coupling g
    let C := TorusConcrete.model B h
    let D := device (2*n) C
    let init := fun m => project (2*n) m (TorusPreparation.initial B h d)
    let A := ClockLocal.sources h C (TorusCauchyLimit.nonzero hg)
    let U := TorusDynamical.lift B h X
    let tangent := fun v : Variation h g T X => ClockTangent.Weak (2*n) C T U v.phase
    (∀ Z : ∀ m, ℝ → Modes m, (∀ m, Z m 0 = init m) → FiniteFlow (2*n) C Z T →
      TorusRealization.Spectral (2*n) U Z T → ClockTangent.Local (2*n) C A Z T Y R G) →
    (∀ i t, t ∈ T.closed → ∃ v : Variation h g T X, tangent v ∧
      smoother (2*n) (v.phase t) = Y i t) →
    (∀ j t, t ∈ T.closed → ∃ v : Variation h g T X, tangent v ∧
      smoother (2*n) (v.phase t) = G j t ∧ ClockProbe.generated v t j) →
    ∀ (e : ∀ m, κ m ↪ Channel),
    let L := fun m => dynamics (D m) (A m) (e m)
    ∃ u : ∀ m, ClockPackets.Family (Spin m),
      (∀ m, ClockBoson.prepared (run D A e L init m) (u m)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ᶠ J in atTop, ∀ t ∈ T.closed,
        dist (observed D (run D A e L init) h u m J t) (X t) < ε ∧
        ∀ r ∈ ball (κ m), 4 * ClockBoson.signal (run D A e L init m) (u m) J t r ^ 2 < ε := by
  let inst := TorusSpinAxes.setup hg
  intro B C D init A U tangent loc impulse clock e L
  apply physicalPulses wide hg h d adm sol e
  intro Z start flow spec
  have nz := TorusCauchyLimit.nonzero hg
  obtain ⟨y,w,est,cl,hy,hw⟩ := ClockTangent.insertionEstimates h nz sol flow spec
    (loc Z start flow spec) (ClockLocal.onlyG h C nz)
  refine ⟨y,w,est,cl,?_,?_⟩
  · intro i t ht
    obtain ⟨v,law,initial⟩ := impulse i t ht
    refine ⟨v,ClockTangent.testedVariation h hg sol flow spec v law,?_⟩
    rw [hy i ht,ClockTangent.transportBack,← initial]
    exact (ClockTangent.weakEnergy h nz sol flow spec law ht T.zero).symm
  intro j t ht
  obtain ⟨v,law,initial,insert⟩ := clock j t ht
  refine ⟨v,ClockTangent.testedVariation h hg sol flow spec v law,?_,insert⟩
  rw [hw j ht,ClockTangent.transportBack,← initial]
  exact (ClockTangent.weakEnergy h nz sol flow spec law ht T.zero).symm
end Gravity.ClockExperiment
