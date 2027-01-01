module
public import Gravity.ClockTranslationForm

/-! The integral of an exact spatial derivative vanishes on the
periodic slice, with the same 1/48 axis as the Hamiltonian. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockTranslation
open TorusFrame (Components)
open TorusLocal (Point)
open TorusWave (d Axis)
open Filter Topology
open scoped ContDiff
variable {q e u v : Components} {A S : Components → ℝ}
  {x y z : ℝ → Components} {p a b : Point} {B : ℝ}
open TorusCoordinates (Mat)
open TorusADM (Split Shift Spatial space)
open TorusTranslationForm (encode smoothShift)
open TorusJetDensity (base unpack)
open TorusCotangent (shift)
open TorusDensitized (H entry)
open TorusLocal (metric)
open HarmonicJets (Index Vec)
open scoped Matrix.Norms.Operator Matrix
variable {N : ℝ} {β : Shift}
open TorusParseval (Torus volume48 K Component)
open TorusModes (Phase symplectic lower)
open TorusTail (smoother)
open ClockLocal (site line)
open TorusGenerator (axis)
open TorusCoefficients (order)
open MeasureTheory Set
variable {s : ℕ} (h : 6 ≤ s) {P U W : Phase}

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance : Measure.IsAddRightInvariant volume48 :=
  inferInstanceAs (Measure.IsAddRightInvariant (volume : Measure Torus))
local instance : IsProbabilityMeasure volume48 :=
  inferInstanceAs (IsProbabilityMeasure (volume : Measure Torus))

theorem lineZero (z : Torus) (i : Axis) : line z i 0 = z := by
  simp [line,show TorusShift.displacement 0 = 0 from rfl]

theorem lineAdd (z : Torus) (i : Axis) (r t : ℝ) :
    line (line z i r) i t = line z i (r+t) := by
  rw [line,line,line,add_smul,add_assoc]
  rfl

theorem periodic (i : Axis) {f g : Torus → ℝ} (cf : Continuous f) (cg : Continuous g)
    (d : ∀ z, HasDerivAt (fun r => f (line z i r)) (g z) 0) :
    (∫ z, g z ∂volume48) = 0 := by
  let F := fun r z => f (line z i r)
  let G := fun r z => g (line z i r)
  have c (r : ℝ) : Continuous (F r) := cf.comp (by unfold line; fun_prop)
  have l (z : Torus) (r : ℝ) (_ : r ∈ (univ : Set ℝ)) :
      HasDerivAt (fun t => F t z) (G r z) r := by
    have e : HasDerivAt (fun t => t - r) 1 r := (hasDerivAt_id' r).sub_const _
    have a := (d (line z i r)).comp_of_eq r e (by simp)
    rw [mul_one] at a
    apply a.congr_of_eventuallyEq
    filter_upwards with t
    simp [lineAdd,F]
  obtain ⟨M,m⟩ := isCompact_univ.exists_bound_of_continuousOn cg.continuousOn
  have j := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := G) (bound := fun _ => M) (μ := volume48) (univ_mem (f := 𝓝 (0:ℝ)))
    (Eventually.of_forall fun r => (c r).aestronglyMeasurable)
    ((c 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (show Continuous (G 0) by simpa [G,lineZero] using cg).aestronglyMeasurable
    (ae_of_all _ fun z r _ => m (line z i r) (mem_univ _))
    (integrable_const _) (ae_of_all _ l)).2
  rw [show G 0 = g by funext z; exact congrArg g (lineZero z i)] at j
  apply j.unique
  apply (hasDerivAt_const (0:ℝ) (∫ z, f z ∂volume48)).congr_of_eventuallyEq
  filter_upwards with r
  exact integral_add_right_eq_self f (TorusShift.displacement (r • axis i))

end Gravity.ClockTranslation
