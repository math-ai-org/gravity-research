module
public import Gravity.ClockSpatialTests
public import Gravity.ClockExtendedWeak

/-! Spatial reconstruction of the smooth phase variation. All mixed
time and spatial derivatives exist in the topology of continuous fields. -/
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

theorem phase (o : IsOpen I) (hi : ClockExtension.Smooth I u) :
    TorusRegularPath.Smooth I (fun t => (u t).fst) ∧
    TorusRegularPath.Smooth I (fun t => (u t).snd) := by
  constructor
  · apply spatial o
    intro j
    obtain ⟨v,c,e⟩ := hi j
    exact ⟨_,(WithLp.fstL 2 ℝ H H).contDiff.comp_contDiffOn c,
      fun t ht => congrArg WithLp.fst (e t ht)⟩
  apply spatial o
  intro j
  obtain ⟨v,c,e⟩ := hi j
  exact ⟨_,(WithLp.sndL 2 ℝ H H).contDiff.comp_contDiffOn c,
    fun t ht => congrArg WithLp.snd (e t ht)⟩

def field (hs : 3 ≤ s) (u : ℝ → Phase) (t : ℝ) := position hs (u t).fst

theorem smoothField (hs : 3 ≤ s) (o : IsOpen I) (hi : ClockExtension.Smooth I u) :
    TorusSpacetime.Smooth I (field hs u) := by
  have e : TorusSpacetime.shifted (field hs u) =
      position hs ∘ orbit (fun t => (u t).fst) := by
    funext p
    apply ContinuousMap.ext
    intro z
    exact (TorusSpacetime.positionShift hs p.2 (u p.1).fst z).symm
  intro t ht
  rw [e]
  exact (position hs).contDiff.contDiffAt.comp _ ((phase o hi).1 t ht)
end Gravity.ClockSpatial
