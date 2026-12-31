module
public import Gravity.TorusSpacetime

/-! Translation equivariance of the Legendre transform. Smoothness
of the momentum is inherited from the field and the local density. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusMomentumPath
open TorusModes TorusFrame TorusParseval TorusGradient TorusTranslation TorusChain
open TorusRegularPath TorusCoefficients TorusResponse TorusTetrad TorusSpacetime
open MeasureTheory Filter Set
open ScalarLocalization (Patch)
open TorusConcrete (model region)
open scoped ContDiff Topology

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance : Measure.IsAddRightInvariant volume48 :=
  inferInstanceAs (Measure.IsAddRightInvariant (volume : Measure Torus))

variable {s : ℕ} (hs : 6 ≤ s) {q : H}

theorem shiftLift {F : Components → TorusEncoding.Mat} (h : onField hs F q) (v : H) (w : Patch) :
    rotate w (TorusResponse.lift hs F q v) =
      TorusResponse.lift hs F (rotate w q) (rotate w v) := by
  have g : onField hs F (rotate w q) := by
    intro z
    rw [positionShift]
    exact h _
  apply TorusProduct.unique (k := s)
  filter_upwards [TorusProduct.shiftRead w s (TorusResponse.lift hs F q v),
    (measurePreserving_add_right volume48 (TorusShift.displacement w)).quasiMeasurePreserving.ae
      ((lifted hs h).2 v), (lifted hs g).2 (rotate w v),TorusProduct.shiftRead w s v] with z a b c d
  rw [a,c,d,positionShift]
  exact b

def momentum (B : ℝ) (hs : 6 ≤ s) (q u : H) :=
  (model B hs).kinetic q u + (model B hs).mixed q

variable (B : ℝ)

theorem shift (h : q ∈ region (order hs)) (u : H) (w : Patch) :
    rotate w (momentum B hs q u) = momentum B hs (rotate w q) (rotate w u) := by
  have p (j) : onField hs (block B localFrame j) q :=
    fun z => blockSmooth B j (TorusTetrad.regular (h z)).2
  simp only [momentum,TorusConcrete.model,coefficients,map_add,map_sum,shiftLift hs (p _),rotateGradient]

variable {I : Set ℝ} {x : ℝ → H} {t : ℝ}

def canonical (B : ℝ) (hs : 6 ≤ s) (x : ℝ → H) (t : ℝ) :=
  momentum B hs (x t) (speed x t)

theorem smooth (a : TorusRegularPath.Smooth I x)
    (d : ∀ r ∈ I, x r ∈ region (order hs)) :
    TorusRegularPath.Smooth I (canonical B hs x) := by
  intro r hr
  obtain ⟨k,m,_⟩ := TorusCoefficients.smooth B hs (e := localFrame) (q := x r)
    (fun z => (TorusTetrad.regular (d r hr z)).2)
  rw [← TorusRegularPath.zero x r] at k m
  have e := ((k.comp _ (a r hr)).clm_apply (smoothSpeed a r hr)).add (m.comp _ (a r hr))
  apply e.congr_of_eventuallyEq
  have g := (a.time hr).continuousAt
    ((TorusConcrete.openRegion (order hs)).mem_nhds (d r hr))
  filter_upwards [(show ContinuousAt Prod.fst (r,(0:Patch)) from continuousAt_fst) g] with p hp
  exact shift hs B hp _ _


def phase (B : ℝ) (hs : 6 ≤ s) (x : ℝ → H) :=
  join x (canonical B hs x)

def tangent (B : ℝ) (hs : 6 ≤ s) (x : ℝ → H) :=
  join (rate x) (rate (canonical B hs x))

theorem velocity (nz : B ≠ 0) (d : x t ∈ region (order hs)) :
    TorusLegendre.velocity (model B hs) (phase B hs x t) = speed x t := by
  have inv := TorusDensity.inverse ((TorusConcrete.atlas hs nz).read _ d) nz
  exact (TorusLegendre.solve (model B hs) (x := phase B hs x t) inv _).mpr rfl

theorem fields (nz : B ≠ 0) (a : TorusRegularPath.Smooth I x)
    (d : ∀ r ∈ I, x r ∈ region (order hs)) :
    TorusFamilies.Smooth I (TorusLocalAtlas.samples (order hs) (model B hs) (phase B hs x)) := by
  intro r hr
  have g := (a.time hr).continuousAt
    ((TorusConcrete.openRegion (order hs)).mem_nhds (d r hr))
  apply (TorusSpacetime.regular (order hs) a r hr).congr_of_eventuallyEq
  filter_upwards [(show ContinuousAt Prod.fst (r,(0:Patch)) from continuousAt_fst) g] with p hp
  apply ContinuousMap.ext
  intro z
  change TorusLocal.sample (order hs) (x p.1,TorusLegendre.velocity (model B hs) (phase B hs x p.1)) _ =
    TorusLocal.sample (order hs) (x p.1,speed x p.1) _
  rw [velocity hs B nz hp]

theorem reference {T : Slab} (nz : B ≠ 0) (a : TorusRegularPath.Smooth T.closed x)
    (d : ∀ r ∈ T.closed, x r ∈ region (order hs))
    (eq : ∀ r, r ∈ T.closed → ∀ w, symplectic s (tangent B hs x r) w =
      TorusConsistency.dH s (model B hs) (phase B hs x r) w) :
    TorusRealization.Reference s (model B hs) (TorusConcrete.atlas hs nz)
      (phase B hs x) (tangent B hs x) T := by
  have b := smooth hs B a d
  have f := a.direction (1,0)
  have g := b.direction (1,0)
  exact ⟨joined a b,(joined f g).mono (fun _ ht => (Ioo_subset_Icc_self ht)),
    fun r hr => derivative a b hr,fun r hr => d r hr,
    bounded a b,bounded f g,fun r hr _ _ => eq r hr _⟩
end Gravity.TorusMomentumPath
