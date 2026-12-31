module
public import Gravity.TorusInstrument
public import Gravity.GraphOneForm

/-! The spin density determines the site data after the copy and
Fourier limits. The observation spacing is removed last. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusObservation
variable {profile : TorusScheme.Profile} [TorusScheme.Coding profile]
open GraphNetwork GraphPeriodic GraphStencil GraphSites GraphProtocol
open GraphApparatus GraphInterference GraphTest TorusModes TorusInstrument
open TorusParseval (Torus)
open TorusLegendre (Coefficients)
open TorusLimit (Apparatus)
open TorusSiteRead (q regular observe)
open Set Filter
open scoped Matrix.Norms.Operator
open scoped Topology ContDiff Matrix

variable {s : ℕ} {C : Coefficients} (h : 3 ≤ s) (B : ℝ)
  {K : Set Phase} {D : ∀ m, Apparatus s C m}

def Result (D : ∀ m, Apparatus s C m) (init : ∀ m, Modes m) (x : Phase)
    (t : ℝ) (F : Stencil) (z : Torus) (u : Settings) (R : Readers) :=
  ∃ ρ : ∀ n, Output (Node n),
    (∀ᶠ n in atTop,
      Qualified (R n) ∧ Iterated D (R n) init t (ρ n) ∧
      IsUnit (GraphInterference.trace (ρ n)) ∧
      readout (net (mesh n) F) (u n) (ρ n) = observe h B z n x ∧
      GraphOneForm.Canonical (net (mesh n) F) (u n) (observe h B z n x) ∧
      ∀ v : Values (Node n),
        ((-(u n).scale) • angles (u n).ref (ρ n)) ⬝ᵥ
          fderiv ℝ (probabilities (net (mesh n) F) (u n)) (observe h B z n x).1 v =
        (observe h B z n x).2 ⬝ᵥ v) ∧
    ∀ f g : GraphTest.Test, Continuous f → Continuous g →
      DifferentiableAt ℝ (localize f z) 0 → DifferentiableAt ℝ (localize g z) 0 →
      Tendsto (fun n => GraphLimit.observe (u n) z f g (ρ n)) atTop
        (𝓝 (contract (q h x z)⁻¹ (grad f z) (grad g z)))

theorem phase {ι κ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
    {N : Net ι κ} {u : Setting ι} {z : Pair κ} (a : Ready N u z) :
    IsUnit (trace (output N u z)) ∧ angles u.ref (output N u z) = θ N u z := by
  have e := a.2.2.1.self_of_nhds
  have v := (direct a.1 e).1
  have d := (immersion a.1 a.2.2.1).1.differentiableAt (by simp)
  constructor
  · rw [output,partialTrace v]
    exact GraphHeat.full e.2
  exact interference u.ref v a.2.2.2 (inactive _ _ _ _ _ d)

theorem measured {F : Stencil} {z : Torus} {u : Settings} {R : Readers}
    (a : ∀ᶠ n in atTop, Configured h B D K F z n (u n) (R n))
    (c : Covers h F K) {U : ℝ → Phase} {Z : ∀ m, ℝ → Modes m} {T : Slab} {t : ℝ}
    (tr : TorusDynamical.FiniteFlow s C Z T) (sp : TorusRealization.Spectral s U Z T)
    (ht : t ∈ T.closed) (k : U t ∈ K) (reg : regular h (U t)) :
    Result h B D (fun m => Z m 0) (U t) t F z u R := by
  let y (n : ℕ) := observe h B z n (U t)
  refine ⟨fun n => output (net (mesh n) F) (u n) (y n),?_,?_⟩
  · filter_upwards [a] with n b
    have e := b.1 _ k
    obtain ⟨p,w⟩ := phase e
    refine ⟨b.2.1,b.2.2 Z U T tr sp t ht k,p,GraphProtocol.read e,
      GraphOneForm.canonical e,fun v => ?_⟩
    dsimp only [y]
    rw [w]
    exact canonicalPair e v
  intro f g cf cg df dg
  have j : ContinuousAt (fun x => (q h (U t) x)⁻¹) z :=
    (TorusSiteRead.joint h reg z).comp (f := fun w => (U t,w)) (continuousAt_const.prodMk
      continuousAt_id)
  exact GraphLimit.refineObservation (s := u) (z := y)
    (a.mono fun _ b => ⟨b.1 _ k,rfl⟩) (TorusSiteRead.sym h (U t))
    (c _ k z).self_of_nhds j cf cg df dg

end Gravity.TorusObservation
