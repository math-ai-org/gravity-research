module
public import Gravity.ClockOpenVariation

/-! Affine perturbations of the field. Recovering the position and
velocity before applying the Legendre map fixes the momentum variation. -/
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

def line (X Z : Field) (r : ℝ) : Field := X + r • Z

theorem origin (X Z : Field) : line X Z 0 = X := by simp [line]

theorem smoothLine (x : TorusSpacetime.Smooth I X) (z : TorusSpacetime.Smooth I Z) (r : ℝ) :
    TorusSpacetime.Smooth I (line X Z r) := fun t ht => (x t ht).add ((z t ht).const_smul r)

theorem inject (hs : 3 ≤ s) : Function.Injective (position hs) := by
  intro p q e
  apply TorusProduct.unique (k := s+1)
  filter_upwards [TorusChain.positionRead hs p,TorusChain.positionRead hs q] with z a b
  rw [← a,← b,e]

theorem stateLine (hs : 3 ≤ s) (x : TorusSpacetime.Smooth I X)
    (z : TorusSpacetime.Smooth I Z) (ht : t ∈ I) (r : ℝ) :
    state s (line X Z r) t = state s X t + r • state s Z t := by
  apply inject hs
  rw [TorusSpacetime.original hs (smoothLine x z r) ht,map_add,map_smul,
    TorusSpacetime.original hs x ht,TorusSpacetime.original hs z ht]
  rfl

theorem speedLine (hs : 3 ≤ s) (o : IsOpen I) (x : TorusSpacetime.Smooth I X)
    (z : TorusSpacetime.Smooth I Z) (ht : t ∈ I) (r : ℝ) :
    speed (state s (line X Z r)) t = speed (state s X) t + r • speed (state s Z) t := by
  have p := temporal (TorusSpacetime.smoothState (smoothLine x z r) s) ht
  have d := (temporal (TorusSpacetime.smoothState x s) ht).add
    ((temporal (TorusSpacetime.smoothState z s) ht).const_smul r)
  have e : rate (state s (line X Z r)) t = rate (state s X) t + r • rate (state s Z) t :=
    p.unique (d.congr_of_eventuallyEq (eventually_of_mem (o.mem_nhds ht) fun _ g => stateLine hs x z g r))
  rw [speed,e,map_add,map_smul]
  rfl

theorem Variation.position (p : Variation B h I X u) (ht : t ∈ I) :
    state s (field (order h) u) t = (u t).fst := by
  apply inject (order h)
  exact TorusSpacetime.original _ (smoothField _ p.opens p.smooth) ht

theorem Variation.regular (p : Variation B h I X u) (nz : B ≠ 0) (ht : t ∈ I) :
    (lift B h X t).fst ∈ chartRegion s (model B h) :=
  TorusDensity.regular (TorusConcrete.atlas h nz) nz
    (TorusEuler.inside h p.spacetime p.chart ht)

theorem Variation.speed (p : Variation B h I X u) (nz : B ≠ 0) (ht : t ∈ I) :
    TorusSpacetime.speed (state s (field (order h) u)) t =
      change (model B h) (lift B h X t) (u t) := by
  obtain ⟨v,d,e⟩ := p.equation t ht
  have a := temporal (TorusSpacetime.smoothState (smoothField (order h) p.opens p.smooth) s) ht
  have b : HasDerivAt (fun r => (u r).fst) v.fst t :=
    (WithLp.fstL 2 ℝ H H).hasFDerivAt.comp_hasDerivAt t d
  have z : rate (state s (field (order h) u)) t = v.fst :=
    a.unique (b.congr_of_eventuallyEq (eventually_of_mem (p.opens.mem_nhds ht) fun _ g => p.position g))
  rw [TorusSpacetime.speed,z]
  exact (split (p.regular nz ht) e).1

end Gravity.ClockSpatial
