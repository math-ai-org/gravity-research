module
public import Gravity.ClockInstantMotion

/-! Differentiate the cutoff pulse at its initial phase point.
An open neighborhood where the cutoff is one gives a full derivative,
even when the observation interval has no interior. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockApprox
open TorusModes TorusEmbedding TorusLegendre TorusConsistency
open TorusScheme TorusTail Filter Set LegendreFlow
open scoped Topology ContDiff
variable {T : Slab} {t : ℝ}
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {X : ℕ → ℝ → E} {Y : ℕ → ℝ → F} {x : ℝ → E} {y : ℝ → F}
open ClockHamilton Realization SpinRealization TorusLimit
open scoped ComplexInnerProductSpace
attribute [local instance] InnerProductSpace.rclikeToReal
variable {s m r : ℕ} {C : Coefficients} {Z : ∀ m, ℝ → Modes m}
  {U V W : ℝ → Phase} {profile : TorusScheme.Profile} [TorusScheme.Coding profile]
open TorusDynamical (FiniteFlow)
open TorusRealization (Spectral)
variable [NormedSpace ℝ E] [NormedSpace ℝ F]
open TorusDynamical (lift)
open TorusSpacetime (Field)
open TorusCauchy (Data)
open TorusFromData (Evolution)
open TorusConcrete (model)
variable {B : ℝ} {D : Data} {R : Field}
open TorusParseval (K volume48)
open TorusParseval (Torus)
open TorusContinuous (realize)
open TorusCoefficients (average)
open ClockLocal (Jet jet)
open ClockSource (reading Background mode)
open ClockCutoff (ratio)
open MeasureTheory
variable (h : 6 ≤ s) {f : Jet → ℝ} {k : K}
open ClockSource (rate)
variable {P Q : Family} {a : K → ℝ → Phase} {d : ℕ}
open ClockSource (adm gauge)
open TorusCoefficients (order)
open HarmonicJets (Index)
open ClockLocal (cutoff)
open SpatialEnergy (Op)
variable {L : ℕ → ℝ → Op Phase} {p : ℕ → ℝ → Form} {q : ℝ → Form}
  {M : ℝ → Op Phase} {b : K → ℝ → Phase}
variable {n : ℕ} {u : ℕ → K → ℝ → Phase}
open ClockExperiment (Sources)
open ClockProbe (Channel)
variable {J : ∀ m, Sources s C m (Bool × Index)} {j : Bool × Index}

variable {S : Slab} {I : Set ℝ}
namespace Initial

theorem nearPacket (reg : Regular h f) {z : Modes m} (a : z ∈ ClockLocal.plateau h m)
    (k : K) :
    vector (cutoff h m (reading h k f)) =ᶠ[𝓝 z]
      fun y => packet s m k (response h f (filtered s m y)) := by
  have v := (ClockLocal.regular h).mem_nhds (ClockLocal.inside h a.2)
  filter_upwards [(ClockLocal.agrees h a (reading h k f)).fderiv (𝕜 := ℝ),
    (filtered s m).continuous.continuousAt v] with x eq r
  have g := reg _ r
  have d : DifferentiableAt ℝ (reading h k f) (filtered s m x) :=
    (smear k).differentiableAt.comp _ ((regular h g).1.differentiableAt (by simp))
  rw [vector,eq,(d.hasFDerivAt.comp x (filtered s m).hasFDerivAt).fderiv,differential h g]
  rfl

theorem sources (sol : Evolution B D T R) (reg : Regular h f)
    (o : Motion s C Z T (lift B h R) V)
    (ok : ∀ᶠ m in atTop, ∀ t ∈ T.closed, Z m t ∈ ClockLocal.plateau h m) :
    let U := lift B h R
    Track T 2 (raw h f Z) (rate h 1 0 U f) ∧
    ∃ Q : Family, Track T 2 Q (rate h 1 1 U f) ∧
      ∀ᶠ m in atTop, ∀ k t, t ∈ T.closed → HasDerivAt (raw h f Z m k) (Q m k t) t := by
  intro U
  have bg := ClockSource.background h sol reg
  let L := response h f
  have cu : ContinuousOn U T.closed := fun t ht => (o.velocity t ht).continuousAt.continuousWithinAt
  have d (t : ℝ) (ht : t ∈ T.closed) : ContDiffAt ℝ ∞ L (U t) :=
    (regular h (bg.density t ht).self_of_nhds).2
  let p := fun m t => step L (filtered s m (Z m t),filtered s m (speed s C Z m t))
  have a := o.position.smooth cu (f := L) fun t ht => (d t ht).of_le (by simp)
  have b := (o.position.prod o.first).smooth (cu.prodMk o.continuous) (f := step L)
    fun t ht => (smoothStep (d t ht)).of_le (by simp)
  refine ⟨track h bg (transmit h bg) a ?_,packets s p,
    track h bg (send h sol reg o.velocity) b (Eventually.of_forall fun _ _ _ _ => rfl),?_⟩
  · filter_upwards [ok] with m e k t ht
    exact (nearPacket h reg (e t ht) k).self_of_nhds
  filter_upwards [ok,finite o.flow] with m e l k t ht
  have v := (l t ht).1
  have a' := chain (regular h (reg _ (ClockLocal.inside h (e t ht).2))).2
    ((filtered s m).hasFDerivAt.comp_hasDerivAt t v)
  exact ((packet s m k).hasFDerivAt.comp_hasDerivAt t a').congr_of_eventuallyEq
    (v.continuousAt.tendsto.eventually (nearPacket h reg (e t ht) k))

end Initial
end Gravity.ClockApprox
