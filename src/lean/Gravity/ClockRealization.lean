module
public import Gravity.ClockSpectrum

/-! Joint conclusion on a single spin state and one orbit. Both
quantifiers over the cutoff precede the choice of time and pulse. -/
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
  {α : Type} [Fintype α] {κ : ℕ → Type} [∀ m, Fintype (κ m)] [∀ m, DecidableEq (κ m)]

theorem realization (hg : g ≠ 0) (h : 6 ≤ 2*n)
    (d : Data) (adm : TorusCanonical.constraints (coupling g) d)
    (sol : Evolution (coupling g) d T X) :
    letI := TorusSpinAxes.setup hg
    let B := coupling g
    let D := device (2*n) (TorusConcrete.model B h)
    let init := fun m => project (2*n) m (TorusPreparation.initial B h d)
    ∀ (A : ∀ m, Sources (2*n) (TorusConcrete.model B h) m α)
      (e : ∀ m, κ m ↪ Mode × α) (L : ∀ m, Dynamics (D m) (A m) (e m)),
    (∀ Z : ∀ m, ℝ → Modes m, (∀ m, Z m 0 = init m) →
      FiniteFlow (2*n) (TorusConcrete.model B h) Z T →
      TorusRealization.Spectral (2*n) (TorusDynamical.lift B h X) Z T →
      ∃ y : Mode × α → Curve T.lo T.hi Phase,
        Estimates A Z T y ∧ ∀ i j r t, r ∈ T.closed → t ∈ T.closed →
          symplectic 0 ((y i).val r) ((y j).val t) = 0) →
    ∃ u : ∀ m, ClockPackets.Family (Spin m),
      (∀ m, ClockBoson.prepared (run D A e L init m) (u m)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ᶠ J in atTop, ∀ t ∈ T.closed,
        dist (observed D (run D A e L init) h u m J t) (X t) < ε ∧
        ∀ r ∈ ball (κ m), 4 * ClockBoson.signal (run D A e L init m) (u m) J t r ^ 2 < ε := by
  let inst := TorusSpinAxes.setup hg
  obtain ⟨_,_,_,_,realize⟩ := TorusTheorem.realization hg n h
  obtain ⟨I,N,β,i,j,v,a,r,eq⟩ := id sol
  obtain ⟨Z,start,_,_,dyn,_⟩ := realize d adm X I T N β i j v a r eq
  intro B D init A e L estimates
  obtain ⟨y,b,k⟩ := estimates Z start dyn.finite dyn.spectral
  obtain ⟨u,prep,q⟩ := suppression D A e L dyn.finite start b k
  have aligned : ∀ᶠ m in atTop, Aligned (D m) (run D A e L init m) (init m) := by
    filter_upwards [dyn.finite] with m hm
    rw [run,← show Z m 0 = init m from start m]
    exact alignment (D m) _ _ _ _ (TorusScheme.regular _ _ _ _ (hm 0 T.zero).1)
  have c := physical hg h d adm sol (run D A e L init) aligned u prep
  refine ⟨u,prep,fun ε he => ?_⟩
  filter_upwards [q ε he,c ε he] with m qm cm
  filter_upwards [qm,cm] with J qJ cJ t ht
  exact ⟨cJ t ht,qJ t ht⟩

end Gravity.ClockExperiment
