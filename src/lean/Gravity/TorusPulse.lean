module
public import Gravity.TorusProfiles

/-! Project the same scalar direction at every cutoff. A fixed pulse
sweeps a compact segment within the regular metric chart. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusPulse
variable {profile : TorusScheme.Profile} [TorusScheme.Coding profile]
open TorusModes TorusEmbedding TorusParseval TorusScheme TorusLimit
open TorusProfiles TorusCoefficients TorusHamiltonian Filter Set
open TorusConcrete (model)
open scoped Topology ContDiff

variable {s : ℕ} {L : System} {x : Phase} {z : ∀ m, Modes m}

theorem stay (v : Phase) (a : ℝ) (h : ∀ r : ℝ, x + r • v ∈ region L)
    (lim : Tendsto (fun m => embed s m (z m)) atTop (𝓝 x)) :
    ∀ᶠ m in atTop, ∀ r : ℝ, |r| ≤ |a| → z m + r • project s m v ∈ domain L s m := by
  let K := (fun r : ℝ => x + r • v) '' Icc (-|a|) |a|
  have compact : IsCompact K := isCompact_Icc.image (by fun_prop)
  obtain ⟨ρ,hρ,tube⟩ := TorusScheme.tube L s compact (by
    rintro _ ⟨r,_,rfl⟩; exact h r)
  have small : Tendsto (fun m => dist (embed s m (z m)) x +
      |a| * dist (embed s m (project s m v)) v) atTop (𝓝 0) := by
    simpa using (lim.dist (tendsto_const_nhds (x := x))).add
      (((seed s v).dist (tendsto_const_nhds (x := v))).const_mul |a|)
  filter_upwards [tube,small.eventually (gt_mem_nhds hρ)] with m hm near
  intro r hr
  refine hm _ ⟨r,abs_le.mp hr,rfl⟩ _ ?_
  rw [map_add,map_smul,add_sub_add_comm,← smul_sub]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs,← dist_eq_norm,← dist_eq_norm]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right hr dist_nonneg)).trans (le_of_lt near)

variable {B t : ℝ} {T : Slab} {N : Torus → ℝ} {β : Torus → TorusADM.Shift}
  {U : ℝ → Phase} {Z : ∀ m, ℝ → Modes m}

def Matches {C : TorusLegendre.Coefficients} (D : ∀ m, Apparatus s C m)
    (Z : ∀ m, ℝ → Modes m) (t : ℝ) (c : Torus → TorusScalarEnergy.Coeff) :=
  ∀ p f, Test p → Test f → ∀ a : ℝ, a ≠ 0 →
    Tendsto (PulseLimit.second (resolution s C) D Z
      (fun m => project s m (displacement s p f)) t a) PulseLimit.order
        (𝓝 (reading c p (grad f)))

theorem measured (h : 6 ≤ s) (nz : B ≠ 0)
    {D : ∀ m, Apparatus s (model B h) m}
    (data : TorusDynamical.Result s (model B h) B (TorusConcrete.atlas h nz) D U Z T)
    (ht : t ∈ T.closed) (adm : ADM (order h) (U t) N β) :
    Matches D Z t (TorusHamiltonian.coefficients (order h) (U t) N β) := by
  have lim : Tendsto (fun m => embed s m (Z m t)) atTop (𝓝 (U t)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [TorusOrders.uniform data.spectral ε hε] with m hm
    rw [dist_eq_norm]
    exact hm t ht
  intro p f hp hf a ha
  let v := displacement s p f
  have d := TorusProfiles.pure (order h) hp hf
  have inside (r : ℝ) : U t + r • v ∈ region (TorusLegendre.system s (model B h)) :=
    TorusLegendre.inside s (model B h) (TorusDensity.regular (TorusConcrete.atlas h nz) nz
      (TorusHamiltonian.regular _ (same _ d adm r)))
  rw [← energyDifference h nz adm d ha]
  apply data.pulse t ht _ v a ha (seed s v) (stay v a inside lim)
  intro r _
  exact (show ContDiffAt ℝ ∞ (LegendreFlow.energy (TorusLegendre.system s (model B h)))
    (U t + r • v) ∧ LegendreFlow.Regular _ _ from interior_subset (inside r)).1.continuousAt

end Gravity.TorusPulse
