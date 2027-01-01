module
public import Gravity.ClockProbeProject

/-! Identify the two pullbacks by testing on every first variation.
The comparison at the cutoff involves derivatives of the original
finite observables along the forward linearized flow. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockExperiment
open SpinRows SpinWave SpinFourier SpinChart SpinRealization
open ClockDecode ClockQuadratureTime ClockHamilton ClockPhaseSpace ClockCutoff
open TorusModes TorusScheme TorusLimit TorusLegendre TorusDynamical
open Set Filter Topology
open scoped ComplexInnerProductSpace ComplexConjugate
open ClockProbe (Channel)
open HarmonicJets (Index)
variable {profile : Profile} [Coding profile] {s m : ℕ} {B : Coefficients}
  {T : Slab} {Z : ∀ m, ℝ → Modes m}
  {A : ∀ m, Sources s B m (Bool × Index)}
  {y : Channel → ClockProbe.Path T} {w : Mode × Index → ClockProbe.Path T}
open TorusEmbedding (project)
open TorusSpacetime (Field)
open HarmonicJets (Index)
open ClockProbe (Variation)
variable {g : ℝ} {X : Field} {h : 6 ≤ s}

structure TestsConverge (h : 6 ≤ s) (g : ℝ) (T : Slab) (X : Field)
    (good : Variation h g T X → Prop) (A : ∀ m, Sources s B m (Bool × Index)) (Z : ∀ m, ℝ → Modes m) : Prop where
  onlyC : ∀ m k i, (A m).G (k,false,i) = 0
  onlyG : ∀ m k i, (A m).C (k,true,i) = 0
  scalarC : ∀ (v : Variation h g T X), good v → ∀ t, t ∈ T.closed → ∀ k i,
    Tendsto (fun m => fderiv ℝ ((A m).C (k,false,i)) (Z m t) (push s B Z T t v.base m))
      atTop (𝓝 (v.dC t (k,i)))
  scalarG : ∀ (v : Variation h g T X), good v → ∀ t, t ∈ T.closed → ∀ k i,
    Tendsto (fun m => fderiv ℝ ((A m).G (k,true,i)) (Z m t) (push s B Z T t v.base m))
      atTop (𝓝 (v.dG t (k,i)))

theorem pullback {good : Variation h g T X → Prop} (flow : FiniteFlow s B Z T) (wide : T.lo < T.hi) (est : Estimates A Z T y)
    (clock : Clocks A Z T w) (test : TestsConverge h g T X good A Z)
    (evolve : ∀ i t, t ∈ T.closed → ∃ v : Variation h g T X, good v ∧ v.base = (y i).val t)
    (insert : ∀ j t, t ∈ T.closed → ∃ v : Variation h g T X,
      good v ∧ v.base = (w j).val t ∧ ClockProbe.generated v t j) :
    ClockProbe.Pullback h g T X good y w := by
  classical
  refine ⟨evolve,insert,?_,?_,rateLimit flow test.onlyG wide est clock⟩
  · intro v hv t ht k i
    apply tested (est.value (k,false,i) t ht) v.base _ (test.scalarC v hv t ht k i)
    filter_upwards [flow] with m hm
    have sol : Path s B m (Z m) T := hm
    simp only [finite,push,dite_eq_left sol,response,Function.comp_apply,
      disappears (test.onlyC m k i),physical]
    exact pullEval _ _ _ _ ht
  intro v hv t ht j
  apply tested (clock j t ht) v.base _ (test.scalarG v hv t ht j.1 j.2)
  filter_upwards [flow] with m hm
  have sol : Path s B m (Z m) T := hm
  simp only [momentum,push,dite_eq_left sol,Function.comp_apply,physical]
  exact pullEval _ _ _ _ ht

end Gravity.ClockExperiment
