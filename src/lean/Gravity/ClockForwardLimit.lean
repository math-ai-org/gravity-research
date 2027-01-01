module
public import Gravity.ClockFilteredSources

/-! Strong convergence of the forward linearization suffices to
identify the measured scalar derivatives of both physical channels. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockLocal
open TorusModes TorusContinuous TorusGradient
open TorusParseval (Torus volume48)
open TorusLocal (Point sample extract)
open TorusFrame (Components)
open TorusCoefficients (order)
open TorusJetDensity (base unpack)
open TorusCauchy (dx)
open TorusGraph (Slot)
open TorusADM (Spatial Split Shift space)
open TorusCoordinates (Mat)
open Set Filter Topology
open scoped Matrix.Norms.Operator Matrix ContDiff
variable {s : ℕ} (h : 6 ≤ s)
open HarmonicJets (Index Vec)
open TorusParseval (K)
open TorusCoefficients (average)
open TorusCauchyLimit (coupling)
open TorusDynamical (lift)
open TorusSpacetime (Field)
open ClockProbe (Variation test)
open ClockSlice (valid)
open MeasureTheory
variable {X : Field} {g t B : ℝ} {T : Slab}
open TorusScheme (filtered bound)
open ClockExperiment (Sources)
open Metric
attribute [local instance] InnerProductSpace.rclikeToReal
variable {m : ℕ}
open TorusEmbedding (embed)
open TorusScheme (nonexpansive)
open TorusFromData (Evolution)
open TorusCauchy (Data)
variable {D : Data} {U : ℝ → Phase} {Z : ∀ m, ℝ → Modes m}
open ClockExperiment (TestsConverge push)
variable {profile : TorusScheme.Profile} [TorusScheme.Coding profile]
  {L : TorusLegendre.Coefficients}

theorem differentialLimit {f : Phase → ℝ} {x u : Phase}
    {z w : ∀ m, Modes m} (p : ∀ᶠ m in atTop, z m ∈ plateau h m)
    (d : ∀ y, valid (order h) y → ContDiffAt ℝ ∞ f y) (reg : valid (order h) x)
    (a : Tendsto (fun m => embed s m (z m)) atTop (𝓝 x))
    (b : Tendsto (fun m => embed s m (w m)) atTop (𝓝 u)) :
    Tendsto (fun m => fderiv ℝ (cutoff h m f) (z m) (w m)) atTop (𝓝 (fderiv ℝ f x u)) := by
  have l := (d x reg).continuousAt_fderiv (by simp)
  have c : Continuous (fun p : (Phase →L[ℝ] ℝ) × Phase => p.1 p.2) := by fun_prop
  have e := (l.tendsto.comp (projectLimit a)).prodMk_nhds (projectLimit b)
  refine (c.continuousAt.tendsto.comp e).congr' ?_
  filter_upwards [p] with m hm
  have e := (d _ (inside h hm.2)).differentiableAt (by simp)
  rw [(agrees h hm f).fderiv_eq,(e.hasFDerivAt.comp _ (filtered s m).hasFDerivAt).fderiv]
  rfl

def forward (L : TorusLegendre.Coefficients) (Z : ∀ m, ℝ → Modes m)
    {h : 6 ≤ s} (v : Variation h g T X) :=
  ∀ t ∈ T.closed, Tendsto (fun m => embed s m (push s L Z T t v.base m)) atTop (𝓝 (v.phase t))

theorem tests (hg : g ≠ 0) (sol : Evolution (coupling g) D T X)
    (flow : TorusDynamical.FiniteFlow s L Z T)
    (spec : TorusRealization.Spectral s (lift (coupling g) h X) Z T) :
    TestsConverge h g T X (forward L Z)
      (sources h L (TorusCauchyLimit.nonzero hg)) Z := by
  have nz := TorusCauchyLimit.nonzero hg
  have p := eventually h sol flow spec
  have a (t : ℝ) (ht : t ∈ T.closed) :
      Tendsto (fun m => embed s m (Z m t)) atTop (𝓝 (lift (coupling g) h X t)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε b
    filter_upwards [TorusOrders.uniform spec ε b] with m hm
    rw [dist_eq_norm]
    exact hm t ht
  refine ⟨onlyC h L nz,onlyG h L nz,?_,?_⟩
  · intro v hv t ht k i
    rw [← linearC v ht hg]
    exact differentialLimit h (p.mono fun _ b => b t ht)
      (fun _ r => smoothBaseC h nz r (k,i)) ((orbit h sol).2 t ht) (a t ht) (hv t ht)
  intro v hv t ht k i
  rw [← linearG v ht]
  exact differentialLimit h (p.mono fun _ b => b t ht)
    (fun _ r => smoothBaseG h r (k,i)) ((orbit h sol).2 t ht) (a t ht) (hv t ht)

end Gravity.ClockLocal
