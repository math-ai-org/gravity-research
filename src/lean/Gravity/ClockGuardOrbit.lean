module
public import Gravity.ClockRegularCut

/-! The auxiliary cutoff is identically one in a neighbourhood of
the entire finite trajectory once the resolution is large enough. -/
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

theorem projectLimit {y : Phase} {z : ∀ m, Modes m}
    (a : Tendsto (fun m => embed s m (z m)) atTop (𝓝 y)) :
    Tendsto (fun m => filtered s m (z m)) atTop (𝓝 y) := by
  have k := filterApprox y
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun m =>
    (dist_triangle _ (TorusModes.filter m y) _).trans
      (add_le_add (nonexpansive m (embed s m (z m)) y) le_rfl)) ?_
  simpa using (a.dist (tendsto_const_nhds (x := y))).add (k.dist (tendsto_const_nhds (x := y)))

theorem uniform (cont : ContinuousOn U T.closed) (rates : TorusOrders.Rapid s U Z T)
    {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ m in atTop, ∀ t ∈ T.closed, dist (filtered s m (Z m t)) (U t) < ε := by
  have k := isCompact_Icc.image_of_continuousOn cont
  filter_upwards [TorusScheme.uniform k (half_pos e),TorusOrders.uniform rates _ (half_pos e)]
    with m d c t ht
  have p := nonexpansive m (embed s m (Z m t)) (U t)
  rw [dist_eq_norm (embed s m (Z m t)) _] at p
  exact (dist_triangle _ (TorusModes.filter m (U t)) _).trans_lt
    ((add_lt_add (p.trans_lt (c t ht)) (d _ ⟨t,ht,rfl⟩)).trans_eq (add_halves ε))

theorem orbit (sol : Evolution B D T X) :
    ContinuousOn (lift B h X) T.closed ∧
      ∀ t ∈ T.closed, valid (order h) (lift B h X t) := by
  obtain ⟨_,_,_,o,sub,u,b,_⟩ := sol
  obtain ⟨J,a,j,w,k⟩ := TorusADMOpen.extend o sub ((TorusPointwise.equivalence _ _).mp u) b
  have v : TorusRegularPath.Smooth T.closed (TorusSpacetime.state s X) :=
    fun t ht => TorusSpacetime.smoothState w s t (j ht)
  have r := TorusMomentumPath.smooth h B v (fun _ ht =>
    TorusEuler.inside h w (fun _ hr z => TorusADM.chart (k _ hr z)) (j ht))
  exact ⟨TorusRegularPath.joined v r,fun t ht => ClockSlice.regularLift h B
    ⟨J,a,j ht,w,k⟩⟩

variable {profile : TorusScheme.Profile} [TorusScheme.Coding profile]
  {L : TorusLegendre.Coefficients}

theorem eventually (sol : Evolution B D T X) (flow : TorusDynamical.FiniteFlow s L Z T)
    (spec : TorusRealization.Spectral s (lift B h X) Z T) :
    ∀ᶠ m in atTop, ∀ t ∈ T.closed, Z m t ∈ plateau h m := by
  obtain ⟨c,r⟩ := orbit h sol
  have k := isCompact_Icc.image_of_continuousOn c
  obtain ⟨a,pos,margin⟩ := k.exists_cthickening_subset_open (regular h)
    (by rintro _ ⟨t,ht,rfl⟩; exact r t ht)
  have dec : Tendsto TorusScheme.radius atTop (𝓝 0) :=
    (tendsto_atTop_mono (f := fun m : ℕ => (m:ℝ)) (g := fun m => (m:ℝ)+1)
      (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  filter_upwards [flow,uniform c spec (half_pos pos),
    dec.eventually (gt_mem_nhds (half_pos pos))] with m hm p δ t ht
  refine ⟨(hm t ht).1.1,mem_iInter₂.mpr fun y hy => ?_⟩
  change TorusScheme.radius m ≤ dist (filtered s m (Z m t)) y
  by_contra! l
  apply hy
  refine margin (mem_cthickening_of_dist_le y (lift B h X t) a _ ⟨t,ht,rfl⟩ ?_)
  rw [dist_comm] at l
  exact (dist_triangle _ (filtered s m (Z m t)) _).trans
    ((add_le_add (l.trans δ).le (p t ht).le).trans_eq (add_halves a))

end Gravity.ClockLocal
