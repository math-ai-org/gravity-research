module
public import Gravity.TorusTranslationForm

/-! Sample the continuous Sobolev representatives of the position,
gradient and momentum on an independent observation grid. Integrals
on the torus use normalized volume, so each of L sites carries 1/L. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusSiteRead
open TorusModes TorusHamiltonian TorusJetDensity TorusContinuous
open TorusADM (Split space Spatial)
open TorusParseval (Torus)
open TorusCoordinates (Mat)
open TorusFrame (Components)
open GraphPeriodic GraphSites GraphProtocol GraphStencil GraphLimit Filter
open scoped Matrix.Norms.Operator
open scoped Topology ContDiff

variable {s : ℕ} (h : 3 ≤ s)

def q (x : Phase) (z : Torus) := space (metric h x z)
def d (x : Phase) (z : Torus) (i : Fin 3) := unpack (derivs h x z i)
def pi (B : ℝ) (x : Phase) (z : Torus) :=
  TorusTranslationForm.pi B (metric h x z) (d h x z) (mom h x z)

def observe (B : ℝ) (z : Torus) (n : ℕ) (x : Phase) : Pair (Axis (Node n)) :=
  (sampleMetric (q h x) z n,fun i => pi h B x (point n z i.1) i.2 / GraphLog.size (Node n))

def regular (x : Phase) := ∀ z, ∃ N β, Split (metric h x z) N β
def domain (x : Phase) (z : Torus) := (metric h x z).det < 0 ∧ IsUnit (q h x z)

theorem sym (x : Phase) (z : Torus) : (q h x z).IsSymm :=
  Matrix.ext fun _ _ => TorusTetrad.symmetry _ _ _

theorem good {x : Phase} (a : regular h x) (z : Torus) :
    domain h x z ∧ ((q h x z)⁻¹).PosDef := by
  obtain ⟨N,β,l⟩ := a z
  exact ⟨⟨TorusCotangent.negative l (TorusTetrad.symmetry _),l.positive.isUnit⟩,
    l.positive.inv⟩

theorem metricSmooth (z : Torus) : ContDiff ℝ ∞ (fun x => metric h x z) := by
  let L := (ContinuousMap.evalCLM ℝ z : Fields →L[ℝ] Components)
  exact contDiff_const.add (unpack.contDiff.comp (L.contDiff.comp
    ((TorusChain.position h).contDiff.comp (WithLp.fstL 2 ℝ H H).contDiff)))

theorem spaceSmooth (z : Torus) : ContDiff ℝ ∞ (fun x => q h x z) :=
  TorusTranslationForm.smoothSpace.comp (metricSmooth h z)

theorem gradientSmooth (z : Torus) : ContDiff ℝ ∞ (fun x => d h x z) := by
  let L := (ContinuousMap.evalCLM ℝ z : Fields →L[ℝ] Components)
  apply contDiff_pi.mpr
  intro i
  exact unpack.contDiff.comp (L.contDiff.comp ((realize h).contDiff.comp
    ((TorusGradient.gradient i).contDiff.comp (WithLp.fstL 2 ℝ H H).contDiff)))

theorem momSmooth (z : Torus) : ContDiff ℝ ∞ (fun x => mom h x z) :=
  (ContinuousMap.evalCLM ℝ z : Fields →L[ℝ] Components).contDiff.comp
    ((realize h).contDiff.comp (WithLp.sndL 2 ℝ H H).contDiff)

theorem jointMetric : Continuous (fun y : Phase × Torus => metric h y.1 y.2) := by
  have c : Continuous (fun y : Phase × Torus => TorusChain.position h y.1.fst y.2) :=
    ((TorusChain.position h).continuous.comp
      ((WithLp.fstL 2 ℝ H H).continuous.comp continuous_fst)).eval continuous_snd
  exact continuous_const.add (unpack.continuous.comp c)

theorem joint {x : Phase} (a : regular h x) (z : Torus) :
    ContinuousAt (fun y : Phase × Torus => (q h y.1 y.2)⁻¹) (x,z) :=
by
  have c : Continuous (fun y : Phase × Torus => q h y.1 y.2) :=
    TorusTranslationForm.smoothSpace.continuous.comp (jointMetric h)
  have t := c.tendsto (x,z)
  exact (GraphRank.smoothInv (A := q h x z) (good h a z).1.2).continuousAt.tendsto.comp t

theorem near {x : Phase} (a : regular h x) (z : Torus) :
    ∀ᶠ y in 𝓝 x, domain h y z := by
  have u := (good h a z).1
  have b := (TorusDensitized.smoothDet.continuous.comp (metricSmooth h z).continuous).continuousAt
    (gt_mem_nhds u.1)
  have c := (spaceSmooth h z).continuous.continuousAt (Units.isOpen.mem_nhds u.2)
  filter_upwards [b,c] with y v w using ⟨v,w⟩

theorem smooth (B : ℝ) (z : Torus) (n : ℕ) {x : Phase} (a : regular h x) :
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (observe h B z n) y := by
  have e : ∀ᶠ y in 𝓝 x, ∀ i : Node n, domain h y (point n z i) :=
    eventually_all.mpr fun _ => near h a _
  filter_upwards [e] with y hy
  apply ContDiffAt.prodMk
  · apply contDiffAt_pi.mpr
    intro i
    exact contDiffAt_pi.mp (sixSmooth.comp (spaceSmooth h (point n z i.1))).contDiffAt i.2
  · apply contDiffAt_pi.mpr
    intro i
    obtain ⟨p,u⟩ := hy i.1
    exact (TorusTranslationForm.smooth (x := y) (g := fun w => metric h w (point n z i.1))
      (D := fun w => d h w (point n z i.1)) (b := fun w => mom h w (point n z i.1))
      p u (metricSmooth h _).contDiffAt (gradientSmooth h _).contDiffAt
      (momSmooth h _).contDiffAt B i.2).div_const _

end Gravity.TorusSiteRead
