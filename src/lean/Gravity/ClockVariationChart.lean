module
public import Gravity.ClockLegendreVariation

/-! The affine family stays in the ADM chart on a neighbourhood of
each time, uniformly in space. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockSpatial
open TorusModes TorusTranslation TorusGenerator TorusGradient TorusRegularPath
open SpatialEnergy (Op)
open TorusWave (Axis)
open ScalarLocalization (Patch)
open Set Filter Topology
open scoped ContDiff
variable {r s : ℕ} {I : Set ℝ} {t : ℝ}
open TorusChain (position)
open TorusSpacetime (Field)
open TorusTail (smoother)
variable {u : ℝ → Phase} {X : Field}
open TorusLegendre (Coefficients chartRegion velocity)
open TorusSymbol (change positionVariation)
open TorusTaylor (hessian)
open TorusConcrete (model)
open TorusDynamical (lift)
open TorusCauchy (Data)
open TorusFromData (Evolution)
open TorusCoefficients (order)
open ClockApprox (RegularSeed)
variable {C : Coefficients} {T : Slab} {B a : ℝ} {D : Data} {n : ℕ}
  {profile : TorusScheme.Profile} [TorusScheme.Coding profile]

open TorusSpacetime (state speed shifted)
open TorusMomentumPath (canonical momentum)
variable {h : 6 ≤ s} {Z : Field}
open TorusRecovery (spacetime SplitField)
open TorusADMOpen (time drift)
open TorusADM (Split)
open TorusParseval (Torus)
open ClockADM (chartAt)
open scoped Matrix.Norms.Operator Matrix

theorem continuousAtTime (p : TorusSpacetime.Smooth I X) (ht : t ∈ I) :
    ContinuousAt X t := by
  have e : X = fun r => shifted X (r,0) := by
    funext r
    exact ContinuousMap.ext fun z => by
      simp [shifted,show TorusShift.displacement 0 = 0 from rfl]
  rw [e]
  exact (p t ht).continuousAt.comp (f := fun r : ℝ => (r,(0:Patch)))
    (show ContinuousAt (fun r : ℝ => (r,(0:Patch))) t by fun_prop)

def valid (X : Field) (t : ℝ) :=
  ∀ z, Split (spacetime X t z) (time X t z) (drift X t z)

theorem nearby (x : TorusSpacetime.Smooth I X) (v : valid X t)
    (z : TorusSpacetime.Smooth I Z) (ht : t ∈ I) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0,t), valid (line X Z p.1) p.2 := by
  have l : ContinuousAt (fun p : ℝ × ℝ => line X Z p.1 p.2) (0,t) :=
    ((continuousAtTime x ht).comp continuousAt_snd).add
      (continuousAt_fst.smul ((continuousAtTime z ht).comp continuousAt_snd))
  have a := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := ((0:ℝ),t))
    (P := fun p y => Split (spacetime (line X Z p.1) p.2 y)
      (time (line X Z p.1) p.2 y) (drift (line X Z p.1) p.2 y)) (fun y _ => by
      have c : ContinuousAt (fun p : (ℝ × ℝ) × Torus => line X Z p.1.1 p.1.2) ((0,t),y) :=
        ContinuousAt.comp (f := Prod.fst) (g := fun p : ℝ × ℝ => line X Z p.1 p.2)
          (x := (((0:ℝ),t),y)) l continuousAt_fst
      have d : ContinuousAt (fun p : (ℝ × ℝ) × Torus => line X Z p.1.1 p.1.2 p.2) ((0,t),y) :=
        c.eval continuousAt_snd
      have k : ContinuousAt (fun p : (ℝ × ℝ) × Torus =>
          spacetime (line X Z p.1.1) p.1.2 p.2) ((0,t),y) :=
        continuousAt_const.add (TorusJetDensity.unpack.continuous.continuousAt.comp d)
      have b : valid (line X Z 0) t := by rw [origin]; exact v
      filter_upwards [k.eventually (TorusADMOpen.near (b y))] with p hp
      exact hp (Matrix.ext fun _ _ => TorusTetrad.symmetry _ _ _))
  exact a.mono fun _ e y => e y (mem_univ _)

theorem Variation.charts (p : Variation B h I X u) (ht : t ∈ I) :
    ∀ᶠ r in 𝓝 (0:ℝ), chartAt (vary h X u r) t := by
  have z := smoothField (order h) p.opens p.smooth
  have a := nearby p.spacetime (p.adm t ht) z ht
  rw [nhds_prod_eq] at a
  obtain ⟨P,hp,V,hv,e⟩ := Filter.mem_prod_iff.mp a
  filter_upwards [hp] with r hr
  exact ⟨I ∩ interior V,p.opens.inter isOpen_interior,
    ⟨ht,mem_interior_iff_mem_nhds.mpr hv⟩,
    fun y hy => smoothLine p.spacetime z r y hy.1,
    fun y hy => e (show (r,y) ∈ P ×ˢ V from ⟨hr,interior_subset hy.2⟩)⟩

theorem region (a : chartAt X t) :
    ∃ J, IsOpen J ∧ t ∈ J ∧ TorusSpacetime.Smooth J X ∧ TorusEuler.regular J X := by
  obtain ⟨J,o,i,v,d⟩ := a
  exact ⟨J,o,i,v,fun _ ht y => TorusADM.chart (d _ ht y)⟩

end Gravity.ClockSpatial
