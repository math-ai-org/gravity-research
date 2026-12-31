module
public import Gravity.TorusFirstVariation

/-! Periodic integration by parts in all three spatial directions.
The cancellation follows by differentiating translation invariance
of the integral of a coefficient times a translated test field. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusWeakForm
open TorusModes TorusLocal TorusParseval TorusTetrad TorusSpacetime TorusFirstVariation
open TorusGenerator TorusGradient TorusChain TorusContinuous MeasureTheory Filter Set
open TorusWave (Axis d)
open TorusBlocks (put)
open TorusGraph (Slot)
open scoped ContDiff Topology

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance : Measure.IsAddRightInvariant volume48 :=
  inferInstanceAs (Measure.IsAddRightInvariant (volume : Measure Torus))

abbrev Test := TorusLocal.Fields

def pair : Family →L[ℝ] Test →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ Test C(Torus,ℝ) ℝ) TorusCoefficients.average).comp
    TorusComposition.applyField

def slot (i : Slot) : TorusContinuous.Fields →L[ℝ] Test :=
  (put i).compLeftContinuous ℝ Torus

theorem integral (F : Family) (w : Test) :
    pair F w = ∫ z, F z (w z) ∂volume48 := rfl

variable {s : ℕ} (hs : 3 ≤ s) {I : Set ℝ} {X : TorusSpacetime.Field} {t : ℝ} (B : ℝ)

theorem timeTest (w : H) :
    sample hs (0,lower 1 w) = slot none (position hs w) := by
  apply ContinuousMap.ext
  intro z
  funext i
  change realize hs (extract i (0,lower 1 w)) z = (Pi.single none (position hs w z) : Point) i
  rcases i with (_|_|i)
  · rw [Pi.single_eq_same]; rfl
  · simp [extract]
  · simp [extract]

theorem spaceTest (w : H) :
    sample hs (w,0) = slot (some none) (position hs w) +
      ∑ i : Axis, slot (d i) (realize hs (gradient i w)) := by
  apply ContinuousMap.ext
  intro z
  funext i
  rw [add_apply,sum_apply,Pi.add_apply,Finset.sum_apply]
  change realize hs (extract i (w,0)) z = (Pi.single (some none) (position hs w z) : Point) i +
    ∑ j : Axis, (Pi.single (d j) (realize hs (gradient j w) z) : Point) i
  rcases i with (_|_|i)
  · simp [extract,d]
  · simp [extract,d,position]
  · simp [extract,d,Pi.single_apply]

theorem variation (g : TorusEuler.regular I X) (ht : t ∈ I) (w : Args) :
    TorusEuler.variation B hs X t w = pair (base B X t) (sample hs w) := by
  rw [integral,TorusEuler.variation]
  simp only [atZero B g ht,localForm]

theorem invariant (g : TorusEuler.regular I X) (ht : t ∈ I) (w : H) (i : Axis) (r : ℝ) :
    pair (form B X (t,r • axis i)) (slot (d i) (realize hs (path i (lower 1 w) r))) =
      pair (base B X t) (slot (d i) (position hs w)) := by
  rw [integral,integral,← integral_add_right_eq_self (μ := volume48)
    (fun z => base B X t z (slot (d i) (position hs w) z)) (TorusShift.displacement (r • axis i))]
  apply integral_congr_ae
  filter_upwards with z
  rw [TorusFirstVariation.value B g ht,atZero B g ht]
  change localForm B X t (z + TorusShift.displacement (r • axis i)) (put (d i) (realize hs (path i (lower 1 w) r) z)) = _
  rw [path,TorusProduct.shiftRealize]
  rfl


theorem byParts (g : TorusEuler.regular I X) (ht : t ∈ I)
    (a : ContDiffAt ℝ ∞ (form B X) (t,0)) (w : H) (i : Axis) :
    pair (space B X t i) (slot (d i) (position hs w)) +
      pair (base B X t) (slot (d i) (realize hs (gradient i w))) = 0 := by
  have p := pair.hasFDerivAt.comp_hasDerivAt (F := Family) (E := Test →L[ℝ] ℝ)
    (𝕜 := ℝ) 0 (dx B a i)
  have b := ((slot (d i)).comp (realize hs)).hasFDerivAt.comp_hasDerivAt
    (F := H) (E := Test) (𝕜 := ℝ) 0 (TorusGenerator.derivative.mp (TorusBessel.derive i w))
  have e := (p.clm_apply b).unique ((hasDerivAt_const (0:ℝ)
    (pair (base B X t) (slot (d i) (position hs w)))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall (invariant hs B g ht w i)))
  simp only [Function.comp_apply,path,zero_smul,TorusShift.rotateZero] at e
  exact e

theorem integrated (hI : IsOpen I) (h : TorusSpacetime.Smooth I X)
    (g : TorusEuler.regular I X) (ht : t ∈ I) (eq : equation B X t)
    (v : TorusContinuous.Fields) :
    pair (time B X t) (slot none v) + ∑ i, pair (space B X t i) (slot (d i) v) =
      pair (base B X t) (slot (some none) v) := by
  let L := fun F : Family => TorusComposition.applyField F
  have e : L (time B X t) (slot none v) + ∑ i, L (space B X t i) (slot (d i) v) =
      L (base B X t) (slot (some none) v) := by
    apply ContinuousMap.ext
    intro z
    rw [add_apply,sum_apply]
    exact pointwise B hI h g ht eq z (v z)
  have b := congrArg TorusCoefficients.average e
  rw [map_add,map_sum] at b
  exact b

theorem weak (hI : IsOpen I) (h : TorusSpacetime.Smooth I X)
    (g : TorusEuler.regular I X) (ht : t ∈ I) (eq : equation B X t) :
    TorusEuler.Weak B hs X t := by
  intro w
  have a := formSmooth B hI h g ht
  have b := ((ContinuousLinearMap.apply ℝ ℝ (slot none (position hs w))).comp pair).hasFDerivAt.comp_hasDerivAt
    (F := Family) (E := ℝ) (𝕜 := ℝ) t (dt B a)
  have c := integrated B hI h g ht eq (position hs w)
  have e := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ =>
    eq_neg_of_add_eq_zero_left (byParts hs B g ht a w i)
  rw [Finset.sum_neg_distrib] at e
  apply HasDerivAt.congr_of_eventuallyEq (b.congr_deriv ?_)
  · filter_upwards [hI.mem_nhds ht] with r hr
    rw [variation hs B g hr,timeTest]
    rfl
  · rw [variation hs B g ht,spaceTest,map_add,map_sum,← c,e,add_assoc,neg_add_cancel,add_zero]
    rfl
end Gravity.TorusWeakForm
