module
public import Gravity.ClockLinearODE

/-! Fundamental solution and inverse obtained independently by solving
linear ODEs. Their product is constant on the whole closed interval. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockLinearODE
open Set Metric Filter Topology
open scoped NNReal
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

variable {T : Slab} {A : ℝ → E →L[ℝ] E}

structure Flow (T : Slab) (A : ℝ → E →L[ℝ] E) where
  fwd : ℝ → E →L[ℝ] E
  back : ℝ → E →L[ℝ] E
  init : fwd 0 = 1
  start : back 0 = 1
  forward : ∀ t ∈ T.closed, HasDerivAt fwd ((A t).comp (fwd t)) t
  backward : ∀ t ∈ T.closed, HasDerivAt back (-((back t).comp (A t))) t

theorem existsFlow (h : ContinuousOn A T.closed) : Nonempty (Flow T A) := by
  let L := ContinuousLinearMap.compL ℝ E E E
  obtain ⟨F,z,u⟩ := solve (L ∘ A) (L.continuous.comp_continuousOn h) 1
  obtain ⟨B,w,v⟩ := solve (fun t => -(L.flip (A t)))
    (L.flip.continuous.comp_continuousOn h).neg 1
  exact ⟨⟨F,B,z,w,u,v⟩⟩

variable (U : Flow T A)

omit [CompleteSpace E] in
theorem Flow.left {t : ℝ} (ht : t ∈ T.closed) (v : E) :
    U.back t (U.fwd t v) = v := by
  let F := fun r => U.back r (U.fwd r v)
  have h (r : ℝ) (hr : r ∈ T.closed) : HasDerivAt F 0 r := by
    have e := (U.backward r hr).clm_apply ((U.forward r hr).clm_apply (hasDerivAt_const r v))
    simpa [F] using! e
  have e := (convex_Icc T.lo T.hi).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := F) (f' := fun _ => 0) (C := 0)
    (fun r hr => (h r hr).hasDerivWithinAt) (fun _ _ => by simp) T.zero ht
  simpa [F,U.init,U.start,sub_eq_zero] using e

omit [CompleteSpace E] in
theorem Flow.right [FiniteDimensional ℝ E] {t : ℝ} (ht : t ∈ T.closed) (v : E) :
    U.fwd t (U.back t v) = v := by
  have inj : Function.Injective (U.fwd t) := Function.LeftInverse.injective (U.left ht)
  have s : Function.Surjective (U.fwd t) :=
    (LinearMap.injective_iff_surjective (f := (U.fwd t).toLinearMap)).mp inj
  obtain ⟨w,rfl⟩ := s v
  rw [U.left ht]

def Flow.between (s : ℝ) (v : E) (t : ℝ) := U.fwd t (U.back s v)

omit [CompleteSpace E] in
theorem Flow.moves (s : ℝ) (v : E) (t : ℝ) (ht : t ∈ T.closed) :
    HasDerivAt (U.between s v) (A t (U.between s v t)) t := by
  simpa [Flow.between] using! (U.forward t ht).clm_apply (hasDerivAt_const t (U.back s v))

omit [CompleteSpace E] in
theorem Flow.pull {X dX : ℝ → E} {t : ℝ} (ht : t ∈ T.closed)
    (d : HasDerivAt X (dX t) t) :
    HasDerivAt (fun r => U.back r (X r)) (U.back t (dX t - A t (X t))) t := by
  simpa [map_sub,sub_eq_neg_add] using! (U.backward t ht).clm_apply d

end Gravity.ClockLinearODE
