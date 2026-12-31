module
public import Gravity.TorusCommute

/-! Differentiating the symmetrizer and principal matrices only
requires the kinetic, shift, lapse, mixed, and inverse metric fields. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusWaveOrbit
open TorusGraph TorusOrbit TorusModes TorusWave TorusJacobian TorusPrincipal
open TorusCharacteristics TorusMaterial TorusMultiplication SpatialEnergy
open ScalarLocalization (Patch)

open scoped ContDiff
variable {I : Set ℝ} {n : WithTop ℕ∞}

theorem proj (i : Slot) : Smooth I (fun _ => slot i) n :=
  fixed _ fun _ _ => rfl

def inject (i : Slot) : H →L[ℝ] G :=
  let B : Slot → H →L[ℝ] H := fun j => if j = i then .id ℝ H else 0
  let A : H →ₗ[ℝ] G := {
    toFun := fun x => WithLp.toLp 2 fun j => B j x
    map_add' := fun _ _ => PiLp.ext fun j => map_add (B j) _ _
    map_smul' := fun _ _ => PiLp.ext fun j => map_smul (B j) _ _ }
  { A with cont := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => (B j).continuous) }

theorem inclusion (i : Slot) : Smooth I (fun _ => inject i) n := by
  apply fixed
  intro w x
  apply PiLp.ext
  intro j
  change TorusTranslation.rotate w ((if j = i then ContinuousLinearMap.id ℝ H else 0) x) =
    (if j = i then ContinuousLinearMap.id ℝ H else 0) (TorusTranslation.rotate w x)
  split
  · rfl
  · exact map_zero _

theorem restSmooth : Smooth I (fun _ => rest) n :=
  (fixed (ContinuousLinearMap.id ℝ G) (fun _ _ => rfl)).sub ((inclusion none).comp (proj none))

theorem rows (f : ℝ → Slot → G →L[ℝ] H) (h : ∀ i, Smooth I (fun t => f t i) n) :
    Smooth I (fun t => blocks (f t)) n := by
  have e : (fun t => blocks (f t)) = fun t => ∑ i, (inject i).comp (f t i) := by
    funext t
    apply ContinuousLinearMap.ext
    intro x
    rw [FunLike.coe_sum,Finset.sum_apply]
    apply PiLp.ext
    intro i
    change f t i x = slot i (∑ j, inject j (f t j x))
    rw [map_sum,Finset.sum_eq_single i]
    · change f t i x = (if i = i then ContinuousLinearMap.id ℝ H else 0) (f t i x)
      rw [ite_eq_left rfl]
      rfl
    · intro j _ hj
      change (if i = j then ContinuousLinearMap.id ℝ H else 0) (f t j x) = _
      rw [ite_eq_right (Ne.symm hj)]
      rfl
    · simp
  rw [e]
  exact smoothSum (fun i t => (inject i).comp (f t i)) fun i => (inclusion i).comp (h i)

def RegularField (I : Set ℝ) (m : ℝ → MatrixField) (n : WithTop ℕ∞ := 1) :=
  ∀ t ∈ I, ContDiffAt ℝ n (fun p : ℝ × Patch => TorusShift.move p.2 (m p.1)) (t,0)

theorem RegularField.lift {m : ℝ → MatrixField} (hm : RegularField I m n) :
    Smooth I (fun t => operator (m t)) n := TorusOrbit.multiplier (m := m) hm

structure Coefficients (I : Set ℝ) (e : ℝ → Chart) (B : ℝ) (n : WithTop ℕ∞ := 1) : Prop where
  lapse : RegularField I (fun t => N (e t)) n
  kinetic : RegularField I (fun t => K (e t) B) n
  shift : ∀ i, RegularField I (fun t => β (e t) i) n
  mixed : ∀ i, RegularField I (fun t => C (e t) B i) n
  spatial : ∀ i j, RegularField I (fun t => q (e t) i j) n

variable {e : ℝ → Chart} {B : ℝ} (hB : B ≠ 0) (h : Coefficients I e B n)
include h

theorem cross :
    Smooth I (fun t => (system (e t) hB).D.cross) n := by
  exact smoothSum (fun i t => ((operator (K (e t) B)).comp (operator (β (e t) i)) +
    operator (C (e t) B i)).comp (slot (d i))) fun i =>
      ((h.kinetic.lift.comp (h.shift i).lift).add
        (h.mixed i).lift).comp (proj _)

theorem massSmooth : Smooth I (fun t => TorusJacobian.mass (system (e t) hB).D) n :=
  h.kinetic.lift.comp h.lapse.lift

theorem forwardSmooth : Smooth I (fun t => forward (system (e t) hB).D) n :=
  restSmooth.add ((inclusion none).comp (((massSmooth hB h).inv
    (fun t => TorusJacobian.invertible (system (e t) hB).D)).comp
      ((proj none).sub ((cross hB h).comp restSmooth))))

theorem backwardSmooth : Smooth I (fun t => backward (system (e t) hB).D) n :=
  restSmooth.add ((inclusion none).comp (((massSmooth hB h).comp (proj none)).add
    ((cross hB h).comp restSmooth)))


theorem raiseSmooth (i : Axis) :
    Smooth I (fun t => raise (wave (system (e t) hB)) i) n :=
  smoothSum (fun j t => (operator (q (e t) i j)).comp (slot (d j))) fun j =>
    (h.spatial i j).lift.comp (proj _)

theorem blockSmooth :
    Smooth I (fun t => energyBlock (wave (system (e t) hB))) n := by
  unfold energyBlock
  apply rows
  rintro (_|_|i)
  · exact proj none
  · exact proj (some none)
  · exact raiseSmooth hB h i

theorem normalSmooth (i : Axis) :
    Smooth I (fun t => normal (wave (system (e t) hB)) i) n := by
  unfold normal
  apply rows
  rintro (_|_|j)
  · exact ((h.shift i).lift.comp (proj none)).add (h.lapse.lift.comp (raiseSmooth hB h i))
  · exact fixed 0 fun _ _ => map_zero _
  · apply ((h.shift i).lift.comp (proj (d j))).add
    by_cases hj : j = i
    · simp only [ite_eq_left hj]
      exact h.lapse.lift.comp (proj none)
    · simp only [ite_eq_right hj]
      exact fixed 0 fun _ _ => map_zero _

theorem metricSmooth (k : ℝ) :
    Smooth I (fun t => metric (wave (system (e t) hB)) k) n :=
  ((forwardSmooth hB h).adjoint.comp ((blockSmooth hB h).comp (forwardSmooth hB h))).scale k

theorem principalSmooth (i : Axis) :
    Smooth I (fun t => principal (wave (system (e t) hB)) i) n :=
  (backwardSmooth hB h).comp ((normalSmooth hB h i).comp (forwardSmooth hB h))

theorem fluxSmooth (k : ℝ) (i : Axis) :
    Smooth I (fun t => metric (wave (system (e t) hB)) k * principal (wave (system (e t) hB)) i) n :=
  (metricSmooth hB h k).comp (principalSmooth hB h i)

end Gravity.TorusWaveOrbit
