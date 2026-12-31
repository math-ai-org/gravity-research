module
public import Gravity.TorusOrbit

/-! A bound for the translation commutator from the derivative of
the coefficient family at zero displacement. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusCommute
open TorusGraph TorusOrbit ScalarLocalization SpatialEnergy Set

variable {a : ℝ → Op G} {I : Set ℝ}

def spatial (a : ℝ → Op G) (t : ℝ) : Patch →L[ℝ] Op G :=
  (fderiv ℝ (orbit a) (t,0)).comp (ContinuousLinearMap.inr ℝ ℝ Patch)

theorem continuous (h : Smooth I a) : ContinuousOn (spatial a) I := by
  intro t ht
  have q := (h t ht).continuousAt_fderiv (by simp)
  have e : ContinuousAt (fun r : ℝ => (r,(0:Patch))) t := by fun_prop
  exact ((q.comp (f := fun r : ℝ => (r,(0:Patch))) e).clm_comp
    (continuousAt_const (y := ContinuousLinearMap.inr ℝ ℝ Patch))).continuousWithinAt

theorem derivative (h : Smooth I a) {t : ℝ} (ht : t ∈ I) (v : Patch) :
    HasFDerivAt (fun w => turn w (a t)) ((conjugate v).comp (spatial a t)) v := by
  let f := fun w : Patch => (t,w)
  have df : HasFDerivAt f (ContinuousLinearMap.inr ℝ ℝ Patch) 0 :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have e : HasFDerivAt (fun w => turn w (a t)) (spatial a t) 0 :=
    ((h t ht).differentiableAt (by simp)).hasFDerivAt.comp _ df
  have ev : HasFDerivAt (fun w : Patch => w-v) (ContinuousLinearMap.id ℝ Patch) v :=
    (hasFDerivAt_id _).sub_const _
  have r := (conjugate v).hasFDerivAt.comp v
    ((show HasFDerivAt (fun w => turn w (a t)) (spatial a t) (v-v) by rw [sub_self]; exact e).comp v (f := fun w : Patch => w-v) ev)
  have eq : (fun w : Patch => conjugate v (turn (w-v) (a t))) = fun w => turn w (a t) := by
    funext w
    change turn v (turn (w-v) (a t)) = _
    rw [turnAdd,add_sub_cancel]
  rw [← eq]
  exact r

theorem estimate (h : Smooth I a) {t : ℝ} (ht : t ∈ I) {c : ℝ} (bound : ‖spatial a t‖ ≤ c) :
    TorusKernel.Lipschitz (a t) c := by
  intro w x
  let f := fun v => turn v (a t)
  have big (v : Patch) (_ : v ∈ univ) : ‖fderiv ℝ f v‖ ≤ c := by
    rw [(derivative h ht v).fderiv]
    refine le_trans (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (spatial a t)) ?_) bound
    intro y
    exact (conjugateBound v _).trans ((spatial a t).le_opNorm y)
  have e := (convex_univ (𝕜 := ℝ) (E := Patch)).norm_image_sub_le_of_norm_fderiv_le
    (fun v _ => (derivative h ht v).differentiableAt) big (mem_univ 0) (mem_univ w)
  rw [atZero,sub_zero] at e
  have eq : (turn w (a t) - a t) (Moves.push w x) =
      TorusTranslation.translate w (a t x) - a t (TorusTranslation.translate w x) := by
    change Moves.push w (a t (Moves.push (-w) (Moves.push w x))) - _ = _
    rw [cancel]
    rfl
  rw [← eq]
  refine ((turn w (a t) - a t).le_opNorm _).trans ?_
  rw [Moves.norm]
  exact mul_le_mul_of_nonneg_right e (norm_nonneg x)

theorem uniform (h : Smooth I a) (compact : IsCompact I) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ t ∈ I, TorusKernel.Lipschitz (a t) c := by
  obtain ⟨c,hc⟩ := compact.exists_bound_of_continuousOn (f := spatial a) (continuous h)
  exact ⟨max c 0,le_max_right _ _,fun t ht => estimate h ht ((hc t ht).trans (le_max_left _ _))⟩

end Gravity.TorusCommute
