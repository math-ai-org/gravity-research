module
public import Gravity.TorusLegendre
public import Gravity.TorusDecode
public import Gravity.EinsteinLimit

/-! Conditional realization on the Sobolev coefficient spaces of the
period-48 torus. Stability for the specific density and its geometric
variation and constraint system remain separate obligations. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusLimit
variable {profile : TorusScheme.Profile} [TorusScheme.Coding profile]
open TorusModes TorusEmbedding TorusScheme TorusLegendre SpinRealization
open Filter SpinContinuum Set LegendreFlow GaugeVariation Realization
open LocalVariation (path)
open scoped ContDiff Topology

variable (s : ℕ) (C : Coefficients) {B g : ℝ}

def resolution := scheme s (velocity C) (action s C)

abbrev Apparatus (m : ℕ) :=
  Device (chart m) (domain (system s C) s m) (restricted (resolution s C) m)

def Joint (D : ∀ m, Apparatus s C m) (Z : ∀ m, ℝ → Modes m) (U : ℝ → Phase) (T : Slab) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ J : ℕ, TorusDecode.count (D m) ≤ (J:ℝ) →
    ∀ t, t ∈ T.closed →
      (∀ r ≤ SpinContinuum.rows m + 1, TorusDecode.stateError (D m) J (Z m) t r ≤
        (SpinContinuum.rows m:ℝ)⁻¹) ∧
      ‖embed s m (TorusDecode.decode (D m) J (Z m 0) t) - U t‖ < ε

theorem conditional {ι Ω Y α : Type} [Fintype ι] [MeasurableSpace Ω]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (μ : MeasureTheory.Measure Ω)
    (frames : α → LocalVariation.Input (system s C) B) (base : α) (unit : 2*B*g^2 = 1) :
    ∃ D : ∀ m, Apparatus s C m, (∀ m, SpinDecode.Observables (D m)) ∧
    ∀ (U V : ℝ → Phase) (T : Slab) (r b c d : ℝ) (δ : ℕ → ℝ),
    T.lo < T.hi → 0 < r → ContinuousOn U T.closed → ContinuousOn V (TimeTest.interiorTime T) →
    0 ≤ b → 0 ≤ c → 0 ≤ d → Tendsto δ atTop (𝓝 0) →
    (∀ t, t ∈ T.core → HasDerivAt U (V t) t) →
    (∀ t, t ∈ T.closed → (U t).fst ∈ chartRegion s C) →
    Stability μ s (velocity C) (action s C) ι U T r b c d δ →
    (∀ a t, t ∈ T.core → U t ∈ (frames a).region) →
    Geometry (path (frames base) U V) (fun a => path (frames a) U V) T →
    Reduction Y (path (frames base) U V) T → Initial (path (frames base) U V) g →
    ∃ Z : ∀ m, ℝ → Modes m, (∀ m, Z m 0 = project s m (U 0)) ∧
      (∀ᶠ m in atTop, Trajectory (chart m) (domain (system s C) s m)
        (restricted (resolution s C) m) (Z m) T) ∧
      EinsteinLimit.Limit (resolution s C) D Z U V T (frames base) g ∧
      Joint s C D Z U T ∧
      ∀ t, t ∈ T.closed → ScalarExperiment.Recovery (resolution s C) D Z t (U t) := by
  obtain ⟨D,obs,main⟩ := EinsteinLimit.conditional (ι := ι) (Y := Y)
    μ (resolution s C) frames base unit
  refine ⟨D,obs,?_⟩
  intro U V T r b c d δ pt pr cont cv hb hc hd small du chartOk estimate frame geom wave init
  have good (t : ℝ) (h : t ∈ T.closed) := TorusLegendre.inside s C (x := U t) (chartOk t h)
  obtain ⟨ρ,pρ,localEst⟩ := localData μ s (velocity C) (action s C) pr cont good estimate
  have reg (t : ℝ) (ht : t ∈ T.core) : HasDerivAt U (V t) t ∧
      ContDiffAt ℝ 1 (energy (system s C)) (U t) ∧ Regular (system s C) (U t) := by
    have k : ContDiffAt ℝ ∞ (energy (system s C)) (U t) ∧ Regular (system s C) (U t) :=
      interior_subset (good t (Ioo_subset_Icc_self ht))
    exact ⟨du _ ht,k.1.of_le (by simp),k.2⟩
  obtain ⟨Z,start,flow,result,read⟩ := main (fun m => project s m (U 0)) U V T ρ b c d δ
    pt pρ cont cv hb hc hd small reg localEst frame geom wave init
  refine ⟨Z,start,flow,result,TorusDecode.joint (s := s) (v := velocity C)
    (l := action s C) D flow result.2.2.2.2.1,fun t ht => read t ht ?_⟩
  filter_upwards [isOpen_interior.mem_nhds (good t ht)] with y hy
  exact (show ContDiffAt ℝ ∞ (energy (system s C)) y ∧ Regular (system s C) y
    from interior_subset hy).2

end Gravity.TorusLimit
