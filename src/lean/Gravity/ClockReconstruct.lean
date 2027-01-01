module
public import Gravity.ClockEulerPDE
public import Gravity.ClockProbeVariation

/-! A smooth solution of the phase variational equation reconstructs
a spacetime tangent, including its clock and momentum variations. -/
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
open TorusParseval (Torus volume48 Component K)
open TorusFrame (Components)
open TorusSpacetime (jet)
open TorusFirstVariation (Family jets form base time space)
open TorusBlocks (put)
open TorusWave (d)
open TorusLocal (integrand)
open TorusTetrad (localFrame)
open TorusEuler (variation)
open ClockADM (chartAt)
open TorusWeakForm (slot)
open TorusContinuous (Fields realize)
open TorusFirstVariation (evaluate)
open TorusFirstVariation (formSmooth localForm dt dx atZero value)
open TorusGraph (Slot)
open TorusPartial (Event)
open TorusCoordinateField (J G)
open TorusJetDensity (good)
open TorusCauchyLimit (coupling)
open HarmonicJets (Index)
open ClockResidual (testAt)
open TorusMetricFlux (test)
variable {κ g : ℝ} {p : Event}
open scoped Matrix.Norms.Operator Matrix
open TorusCauchyLimit (calibration nonzero)

theorem Variation.tangent (m : Variation (coupling g) h I X u) (hg : g ≠ 0)
    (sub : T.closed ⊆ I) (sol : Evolution (coupling g) D T X) :
    ClockWave.Tangent T (g^2) X (vary h X u) (ClockJoint.signal X (field (order h) u)) := by
  obtain ⟨_,_,_,_,_,_,_,_,e⟩ := sol
  have k : T.core ⊆ I := Ioo_subset_Icc_self.trans sub
  have z := smoothField (order h) m.opens m.smooth
  have d (q : Event) (t : q.1 ∈ I) : good (J (vary h X u 0) q) := by
    rw [vary,origin]
    exact m.chart _ t _
  refine ⟨⟨origin X _,?_,?_,?_,?_,?_,?_,?_,?_⟩,
    fun _ ht => m.charts (sub ht),?_,I,m.opens,sub,?_⟩
  · intro p ht
    filter_upwards [m.charts (k ht)] with r hr
    obtain ⟨V,o,t,x,c⟩ := hr
    exact ⟨V,TorusBianchi.region o x c,t⟩
  · intro p ht i j
    exact (ClockJoint.density (m.jets (k ht)) (d p (k ht)) i j).atPoint.differentiableAt (by simp)
  · intro p ht i
    exact (ClockJoint.field (m.jets (k ht)) i).atPoint.differentiableAt (by simp)
  · intro p ht
    exact ClockJoint.source (m.jets (k ht)) (d p (k ht)) _
  · intro p ht i
    exact (ClockJoint.contracted (m.jets (sub ht)) (d p (sub ht)) i).scalar
  · intro p ht
    have v : ∀ᶠ q : Event in 𝓝 p, q.1 ∈ I := continuousAt_fst (m.opens.mem_nhds (sub ht))
    exact v.mono fun _ t => ClockJoint.measure m.spacetime z m.chart t
  · intro p ht
    exact m.metric (nonzero hg) (calibration hg) (sub ht) (e _ ht)
  · intro p ht
    exact m.matter (nonzero hg) (k ht)
  · intro t ht y
    exact (ClockJoint.metric (m.jets (p := (t,y)) (sub ht))).continuousAt
  · exact fun _ ht => ClockJoint.uniform m.opens m.spacetime z m.chart ht

theorem Variation.probe (m : Variation (coupling g) h I X u) (hg : g ≠ 0)
    (sub : T.closed ⊆ I) (sol : Evolution (coupling g) D T X) :
    ∃ v : ClockProbe.Variation h g T X, v.phase = u ∧ v.family = vary h X u := by
  refine ⟨⟨_,_,u,m.tangent hg sub sol,?_,fun _ ht => m.differential (nonzero hg) (sub ht)⟩,
    rfl,rfl⟩
  intro t ht y
  exact (m.jets (p := (t,y)) (sub ht)).atPoint.continuousAt

include profile in
theorem reconstruct (h : 6 ≤ 2*n) (hg : g ≠ 0) (sol : Evolution (coupling g) D T X)
    (ha : a ∈ T.closed) {x : Phase} (hx : RegularSeed x) :
    ∃ v : ClockProbe.Variation h g T X,
      ClockTangent.Weak (2*n) (model (coupling g) h) T (lift (coupling g) h X) v.phase ∧
      smoother (2*n) (v.phase a) = x := by
  obtain ⟨I,u,sub,m,w,b⟩ := solution (profile := profile) h (nonzero hg) sol ha hx
  obtain ⟨v,rfl,_⟩ := m.probe hg sub sol
  exact ⟨v,w,b⟩

end Gravity.ClockSpatial
