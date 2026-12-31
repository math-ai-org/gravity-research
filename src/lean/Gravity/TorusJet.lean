module
public import Gravity.TorusGenerator

/-! Differentiating a translated coefficient preserves joint
smoothness in time and space. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusJet
open TorusModes TorusGradient TorusOrbit TorusGenerator TorusTranslation
open TorusFlux TorusWave SpatialEnergy Filter
open ScalarLocalization (Patch)
open scoped ContDiff Topology

variable {I : Set ℝ} {A : ℝ → Op H} {t : ℝ}

theorem slice {f : ℝ → Op H} {r : ℝ} (h : DifferentiableAt ℝ (orbit f) (r,0)) :
    DifferentiableAt ℝ (fun w => turn w (f r)) 0 :=
  h.comp (f := fun w : Patch => (r,w)) 0 (by fun_prop)

theorem atTime (h : Smooth I A ∞) (ht : t ∈ I) :
    DifferentiableAt ℝ (fun w => turn w (A t)) 0 :=
  slice (f := A) ((h t ht).differentiableAt (by simp))

theorem translated {a : Op H} (ha : DifferentiableAt ℝ (fun w => turn w a) 0)
    (w : Patch) (i : Axis) : turn w (diff i a) = fderiv ℝ (fun v => turn v a) w (axis i) := by
  let f := fun v => turn v a
  have he : HasFDerivAt f (fderiv ℝ f 0) (w-w) := by rw [sub_self]; exact ha.hasFDerivAt
  have ev := (hasFDerivAt_id w (𝕜 := ℝ)).sub_const w
  have d := (conjugate w).hasFDerivAt.comp w (he.comp w (f := fun y => y-w) ev)
  have e : (conjugate w) ∘ f ∘ (fun y => y-w) = f := by
    funext y
    change turn w (turn (y-w) a) = _
    rw [turnAdd,add_sub_cancel]
  rw [e] at d
  exact (DFunLike.congr_fun d.fderiv (axis i)).symm

theorem smoothDiff (h : Smooth I A ∞) (i : Axis) :
    Smooth I (fun t => diff i (A t)) ∞ := by
  intro t ht
  let F := fun p : ℝ × Patch => fun v : Patch => turn v (A p.1)
  have hf : ContDiffAt ℝ ∞ (Function.uncurry F) ((t,(0:Patch)),(0:Patch)) :=
    (h t ht).comp (g := orbit A) (f := fun p : (ℝ × Patch) × Patch => (p.1.1,p.2)) _ (show ContDiffAt ℝ ∞ (fun p : (ℝ × Patch) × Patch => (p.1.1,p.2))
      ((t,(0:Patch)),(0:Patch)) by fun_prop)
  have d : ContDiffAt ℝ ∞ (fun p : ℝ × Patch => fderiv ℝ (F p) p.2 (axis i)) (t,0) :=
    (hf.fderiv (g := Prod.snd) contDiffAt_snd (m := ∞) (by simp)).clm_apply contDiffAt_const
  have localAt : ∀ᶠ p : ℝ × Patch in 𝓝 (t,0), ContDiffAt ℝ 1 (orbit A) (p.1,0) :=
    (show ContinuousAt (fun p : ℝ × Patch => (p.1,(0:Patch))) (t,0) by fun_prop)
      (((h t ht).of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp))
  apply d.congr_of_eventuallyEq
  filter_upwards [localAt] with p hp
  exact translated (slice (f := A) (hp.differentiableAt (by simp))) _ _

theorem weight (s : ℕ) : Smooth I (fun _ => lower s) ∞ := by
  apply fixed
  intro w x
  refine lp.ext (funext fun j => ?_)
  change rotate w (lower s x) j = lower s (rotate w x) j
  simp only [TorusTranslation.value,lower,applyMul,show factor s (reverse j) = factor s j by
    simp [factor,TorusModes.weight,frequency,reflect]]
  ring

theorem direction (i : Axis) : Smooth I (fun _ => gradient i) ∞ := by
  apply fixed
  intro w x
  refine lp.ext (funext fun j => ?_)
  change rotate w (gradient i x) j = gradient i (rotate w x) j
  rw [TorusTranslation.value,coeff,coeff,opposite,coeff,TorusTranslation.value,reflected,
    Complex.conj_re,Complex.conj_im,show reverse (reverse j) = j by change (- -j.1,j.2) = j; simp]
  ring

end Gravity.TorusJet
