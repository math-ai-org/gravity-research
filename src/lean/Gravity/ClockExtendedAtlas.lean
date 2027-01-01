module
public import Gravity.ClockSmoothInsertion

/-! Coefficients on a neighbourhood of the closed time slab. The
background must be regular there, but the nonlinear field equations
will only be used on the original slab. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockExtension
open TorusModes TorusScheme TorusLegendre TorusEmbedding TorusConsistency
open TorusRealization TorusPhysical TorusLocalAtlas TorusDensityHessian
open ClockApprox (Operators Fast RegularSeed)
open ClockTangent (Stable Controlled linear coarse)
open SpatialEnergy (Op)
open Set Filter Topology LegendreFlow
open scoped ContDiff
attribute [local instance] InnerProductSpace.rclikeToReal
variable {s n m : ℕ} {C : TorusLegendre.Coefficients} {T : Slab} {B : ℝ}
  {U : ℝ → Phase} {A : TorusDensity.Atlas s C B} {hs : 3 ≤ s}
  {profile : TorusScheme.Profile} [TorusScheme.Coding profile]
  {L : ℕ → ℝ → Op Phase} {Z : ∀ m, ℝ → Modes m} {t a : ℝ}

theorem density (loc : Local hs A) (W : Frames A)
    (cont : ∀ t ∈ T.closed, ContinuousAt U t) (reg : ∀ t ∈ T.closed, (U t).fst ∈ A.region)
    (path : TorusFamilies.Smooth T.closed (samples hs C U)) :
    TorusSecond.SmoothDensity T.closed (fun t => select W (U t)) B
      (fun t => TorusBlocks.potential (family hs C B loc.frame (U t))) := by
  have inside (t : ℝ) (ht : t ∈ T.closed) : ∀ᶠ r in 𝓝 t, (U r).fst ∈ A.region :=
    cont t ht ((TorusDensity.openPhase A).mem_nhds (reg t ht))
  apply TorusFamilies.density (e := loc.frame) (f := fun t => family hs C B loc.frame (U t)) path
  · intro t ht
    filter_upwards [inside t ht] with r hr
    intro z
    exact ⟨(congrFun (selected W hr) z).trans (loc.generate (state C (U r)) hr z),
      loc.smooth (state C (U r)) hr z⟩
  · intro t ht
    filter_upwards [inside t ht] with r hr
    exact TorusDensityHessian.value (TorusLocalAtlas.regular loc hr)

def samplesAt (s : ℕ) (U : ℝ → Phase) (m : ℕ) (t : ℝ) := coarse s m (U t)

theorem rates (hi : ∀ j, Bounded U T j) (s : ℕ) : Spectral s U (samplesAt s U) T := by
  have id : Fast T (fun _ => U) U := fun _ _ =>
    ⟨0,le_rfl,Eventually.of_forall fun _ _ _ => by simp⟩
  unfold Spectral TorusOrders.Rapid
  simp only [samplesAt,ClockTangent.coarseImage]
  exact id.filter hi

theorem band (hi : ∀ j, Bounded U T j) (cont : ContinuousOn U T.closed)
    (ins : ∀ t ∈ T.closed, U t ∈ region (system s C)) :
    ∀ᶠ m in atTop, ∀ t ∈ T.closed, samplesAt s U m t ∈ domain (system s C) s m := by
  obtain ⟨a,ha,h⟩ := tubePath _ s cont ins
  have q : Fast T (fun m t => embed s m (samplesAt s U m t)) U := rates hi s
  filter_upwards [q.small ha,h] with m e b t ht
  exact b t ht _ (e t ht).le

structure Bundle (s : ℕ) (C : TorusLegendre.Coefficients) (T : Slab) (U : ℝ → Phase)
    (L : ℕ → ℝ → Op Phase) : Prop where
  continuous : ContinuousOn U T.closed
  high : ∀ j, Bounded U T j
  regular : ∀ t ∈ T.closed, U t ∈ region (system s C)
  operators : Operators s C T U L
  control : ∀ p : ℕ, ∃ b c, 0 ≤ b ∧ 0 ≤ c ∧ ∀ᶠ m in atTop,
    Stable (2*p) (linear s C (samplesAt s U m)) T b c

end Gravity.ClockExtension
