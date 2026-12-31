module
public import Gravity.SpinTwist

noncomputable section
@[expose] public section
namespace Gravity.SpinMotion
open SpinRows SpinChart Filter Set
open scoped Topology ComplexInnerProductSpace ComplexConjugate ContDiff

variable {σ : Type} [Fintype σ]

structure Motion (σ : Type) [Fintype σ] where
  run : Row σ → Row σ
  back : Row σ → Row σ
  left : Function.LeftInverse back run
  right : Function.RightInverse back run
  smooth : ContDiff ℝ ∞ run
  reverse : ContDiff ℝ ∞ back
  form : ∀ z u v, omega (fderiv ℝ run z u) (fderiv ℝ run z v) = omega u v

def Motion.comp (A B : Motion σ) : Motion σ where
  run := A.run ∘ B.run
  back := B.back ∘ A.back
  left x := by simp only [Function.comp_apply,A.left _,B.left _]
  right x := by simp only [Function.comp_apply,B.right _,A.right _]
  smooth := A.smooth.comp B.smooth
  reverse := B.reverse.comp A.reverse
  form z u v := by
    rw [fderiv_comp _ (A.smooth.differentiable (by simp) _) (B.smooth.differentiable (by simp) _)]
    simp only [ContinuousLinearMap.comp_apply,A.form,B.form]

def turn (w : σ → ℝ) (f : ℝ → ℝ) (h : ContDiff ℝ ∞ f) : Motion σ where
  run := SpinTwist.turn w f
  back := SpinTwist.turn w (-f)
  left := SpinTwist.undo w f
  right x := by simpa only [neg_neg] using SpinTwist.undo w (-f) x
  smooth := SpinTwist.smooth w h
  reverse := SpinTwist.smooth w h.neg
  form := SpinTwist.symplectic w h

structure Linear (σ : Type) [Fintype σ] where
  run : Row σ →L[ℝ] Row σ
  back : Row σ →L[ℝ] Row σ
  left : Function.LeftInverse back run
  right : Function.RightInverse back run
  form : ∀ u v, omega (run u) (run v) = omega u v

def Linear.inv (A : Linear σ) : Linear σ where
  run := A.back
  back := A.run
  left := A.right
  right := A.left
  form u v := by
    rw [← A.form (A.back u) (A.back v),A.right _,A.right _]

def Linear.motion (A : Linear σ) : Motion σ where
  run := A.run
  back := A.back
  left := A.left
  right := A.right
  smooth := A.run.contDiff
  reverse := A.back.contDiff
  form z u v := by rw [A.run.hasFDerivAt.fderiv];exact A.form u v

def Linear.conjugate (A : Linear σ) (M : Motion σ) :=
  A.motion.comp (M.comp A.inv.motion)

theorem Linear.action (A : Linear σ) (M : Motion σ) (x : Row σ) :
    (A.conjugate M).run x = A.run (M.run (A.back x)) := rfl

def Supported (M : Motion σ) (r : ℝ) := ∀ x, r ≤ ‖x‖ → M.run x = x

theorem shrink (A : Linear σ) {r : ℝ} (p : 0 < r) :
    ∃ d : ℝ, 0 < d ∧ d ≤ r ∧ ∀ M, Supported M d → Supported (A.conjugate M) r := by
  let d := r / (1 + ‖A.run‖)
  have h : 0 < d := by unfold d; positivity
  have e : d * (1 + ‖A.run‖) = r := div_mul_cancel₀ r (by positivity)
  refine ⟨d,h,by nlinarith [norm_nonneg A.run],?_⟩
  intro M s x hx
  have t : d ≤ ‖A.back x‖ := by
    have k := A.run.le_opNorm (A.back x)
    rw [A.right _] at k
    by_contra! b
    nlinarith [norm_nonneg A.run]
  rw [Linear.action,s _ t,A.right _]

theorem bounded {M : Motion σ} {r : ℝ} (s : Supported M r) {x : Row σ} (h : ‖x‖ < r) :
    ‖M.run x‖ < r := by
  by_contra! e
  have k := M.left.injective (s _ e)
  rw [k] at e
  exact h.not_ge e

theorem product {M N : Motion σ} {d r : ℝ} (a : Supported M r) (b : Supported N d)
    (h : d ≤ r) : Supported (M.comp N) r := by
  intro x hx
  change M.run (N.run x) = x
  rw [b _ (h.trans hx),a _ hx]

end Gravity.SpinMotion
