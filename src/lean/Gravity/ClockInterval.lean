module
public import Gravity.ClockRealization
public import Gravity.ClockTestedResponses
public import Gravity.ClockSymbolFlow

/-! On a time interval of positive length, the spin conclusion follows
from convergence of the cutoff responses and existence of physical
variations. No bracket assumption enters the limit. -/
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

def dynamics {profile : Profile} [Coding profile] {s m : ℕ} {B : Coefficients}
    {α ι : Type} [Fintype ι] [DecidableEq ι] (D : Apparatus s B m)
    (A : Sources s B m α) (e : ι ↪ Mode × α) : Dynamics D A e :=
  Classical.choice (ClockFlow.construct (channels D A e) _ D.symbol.1
    (fun i => (extension D (A.regC (e i))).choose_spec.2.1.1))

theorem onInterval (wide : T.lo < T.hi) (hg : g ≠ 0) (h : 6 ≤ 2*n)
    (d : Data) (adm : TorusCanonical.constraints (coupling g) d)
    (sol : Evolution (coupling g) d T X) :
    letI := TorusSpinAxes.setup hg
    let B := coupling g
    let D := device (2*n) (TorusConcrete.model B h)
    let init := fun m => project (2*n) m (TorusPreparation.initial B h d)
    ∀ (A : ∀ m, Sources (2*n) (TorusConcrete.model B h) m (Bool × Index))
      (e : ∀ m, κ m ↪ ClockProbe.Channel),
    let L := fun m => dynamics (D m) (A m) (e m)
    (∀ Z : ∀ m, ℝ → Modes m, (∀ m, Z m 0 = init m) →
      FiniteFlow (2*n) (TorusConcrete.model B h) Z T →
      TorusRealization.Spectral (2*n) (TorusDynamical.lift B h X) Z T →
      ∃ (good : Variation h g T X → Prop) (y : ClockProbe.Channel → ClockProbe.Path T) (w : Mode × Index → ClockProbe.Path T),
        Estimates A Z T y ∧ Clocks A Z T w ∧ TestsConverge h g T X good A Z ∧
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
  apply realization hg h d adm sol A e L
  intro Z start flow spectral
  obtain ⟨good,y,w,est,clock,test,ev,ins⟩ := limits Z start flow spectral
  exact ⟨y,est,ClockProbe.isotropic hg adm sol wide
    (pullback flow wide est clock test ev ins)⟩

end Gravity.ClockExperiment
