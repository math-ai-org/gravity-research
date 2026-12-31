module
public import Gravity.GraphCoordinates
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! A differentiable left inverse supplies the rank proof. The
phase is the minimum-norm lift of a prescribed covector. -/
noncomputable section
@[expose] public section
namespace Gravity.GraphRank
open GraphLog GraphCoordinates Filter
open scoped Matrix.Norms.Operator
open scoped ContDiff Matrix Topology

variable {κ σ : Type} [Fintype κ] [DecidableEq κ] [Fintype σ]
abbrev Chart (κ σ : Type) := (κ → ℝ) → (σ → ℝ)
def jac (f : Chart κ σ) (q : κ → ℝ) := LinearMap.toMatrix' (fderiv ℝ f q).toLinearMap
def gram (f : Chart κ σ) (q : κ → ℝ) := (jac f q)ᵀ * jac f q

def phase (b : ℝ) (f : Chart κ σ) (q π : κ → ℝ) : σ → ℝ :=
  (-b⁻¹) • jac f q *ᵥ ((gram f q)⁻¹ *ᵥ π)

def momentum (b : ℝ) (f : Chart κ σ) (q : κ → ℝ) (θ : σ → ℝ) :=
  (-b) • ((jac f q)ᵀ *ᵥ θ)

variable {f : Chart κ σ} {q : κ → ℝ}

omit [Fintype σ] in
theorem applyJac (f : Chart κ σ) (q v : κ → ℝ) :
    jac f q *ᵥ v = fderiv ℝ f q v := LinearMap.toMatrix'_mulVec _ _

theorem rank {g : Chart σ κ} (df : DifferentiableAt ℝ f q)
    (dg : DifferentiableAt ℝ g (f q)) (h : ∀ᶠ x in 𝓝 q, g (f x) = x) :
    IsUnit (gram f q) := by
  have left : (fderiv ℝ g (f q)).comp (fderiv ℝ f q) = ContinuousLinearMap.id ℝ _ :=
    (dg.hasFDerivAt.comp q df.hasFDerivAt).fderiv.symm.trans
      ((EventuallyEq.fderiv_eq (𝕜 := ℝ) (show g ∘ f =ᶠ[𝓝 q] id from h)).trans fderiv_id)
  have inj : Function.Injective (jac f q).mulVecLin := by
    intro x y e
    simp only [Matrix.mulVecLin_apply,applyJac] at e
    have a (v : κ → ℝ) : fderiv ℝ g (f q) (fderiv ℝ f q v) = v :=
      DFunLike.congr_fun left v
    exact (a x).symm.trans ((congrArg (fderiv ℝ g (f q)) e).trans (a y))
  apply Matrix.mulVec_injective_iff_isUnit.mp
  change Function.Injective (gram f q).mulVecLin
  rw [← LinearMap.ker_eq_bot,gram,Matrix.ker_mulVecLin_transpose_mul_self]
  exact LinearMap.ker_eq_bot.mpr inj

theorem recover {b : ℝ} (hb : 0 < b) (h : IsUnit (gram f q)) (π : κ → ℝ) :
    momentum b f q (phase b f q π) = π := by
  rw [momentum,phase,Matrix.mulVec_smul,Matrix.mulVec_mulVec _ (jac f q)ᵀ,
    Matrix.mulVec_mulVec,show (jac f q)ᵀ * jac f q = gram f q from rfl,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h),
    Matrix.one_mulVec,smul_smul,neg_mul_neg,mul_inv_cancel₀ hb.ne',one_smul]

theorem canonical {b : ℝ} (hb : 0 < b) (h : IsUnit (gram f q)) (π v : κ → ℝ) :
    ((-b) • phase b f q π) ⬝ᵥ fderiv ℝ f q v = π ⬝ᵥ v := by
  rw [← applyJac,Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,Matrix.mulVec_smul]
  exact congrArg (fun x => x ⬝ᵥ v) (recover hb h π)

theorem smoothInv {A : Mat κ} (h : IsUnit A) :
    ContDiffAt ℝ ∞ (fun B : Mat κ => B⁻¹) A := by
  simp only [Matrix.nonsing_inv_eq_ringInverse]
  obtain ⟨u,rfl⟩ := h
  exact contDiffAt_ringInverse ℝ u

theorem jacSmooth (hf : ContDiffAt ℝ ∞ f q) (i : σ) (j : κ) :
    ContDiffAt ℝ ∞ (fun x => jac f x i j) q := by
  simp only [jac,LinearMap.toMatrix'_apply,ContinuousLinearMap.coe_coe]
  exact contDiffAt_pi.mp ((hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const) i

theorem gramSmooth (hf : ContDiffAt ℝ ∞ f q) :
    ContDiffAt ℝ ∞ (gram f) q := by
  apply matrix
  intro i j
  simp only [gram,Matrix.mul_apply,Matrix.transpose_apply]
  exact ContDiffAt.sum fun k _ => (jacSmooth hf k i).mul (jacSmooth hf k j)

theorem phaseSmooth (hf : ContDiffAt ℝ ∞ f q) (h : IsUnit (gram f q))
    (b : ℝ) (π : κ → ℝ) : ContDiffAt ℝ ∞
      (fun z : (κ → ℝ) × (κ → ℝ) => phase b f z.1 z.2) (q,π) := by
  have a (i : σ) (j : κ) : ContDiffAt ℝ ∞
      (fun z : (κ → ℝ) × (κ → ℝ) => jac f z.1 i j) (q,π) :=
    (jacSmooth hf i j).comp (q,π) (f := Prod.fst) contDiffAt_fst
  have d (i j : κ) : ContDiffAt ℝ ∞
      (fun z : (κ → ℝ) × (κ → ℝ) => (gram f z.1)⁻¹ i j) (q,π) :=
    (entry i j).contDiff.contDiffAt.comp (q,π)
      (((smoothInv h).comp q (gramSmooth hf)).comp (q,π) (f := Prod.fst) contDiffAt_fst)
  apply contDiffAt_pi.mpr
  intro i
  simp only [phase,Pi.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct]
  exact contDiffAt_const.mul (ContDiffAt.sum fun j _ => (a i j).mul
    (ContDiffAt.sum fun k _ => (d j k).mul (by fun_prop)))


open Set

theorem scale {K : Set ((κ → ℝ) × (κ → ℝ))} (hk : IsCompact K)
    (h : ∀ z ∈ K, ContDiffAt ℝ ∞ f z.1 ∧ IsUnit (gram f z.1)) :
    ∃ b : ℝ, 0 < b ∧ ∀ z ∈ K, ∀ i, |phase b f z.1 z.2 i| < Real.pi := by
  have a : ContinuousOn (fun z => phase 1 f z.1 z.2) K :=
    fun z hz => (phaseSmooth (h z hz).1 (h z hz).2 1 z.2).continuousAt.continuousWithinAt
  obtain ⟨c,hc⟩ := hk.exists_bound_of_continuousOn a
  let b := (|c| + 1) / Real.pi
  have p : 0 < b := by unfold b; positivity
  refine ⟨b,p,?_⟩
  intro z hz i
  have e : phase b f z.1 z.2 i = phase 1 f z.1 z.2 i / b := by
    simp [phase,div_eq_mul_inv,mul_comm]
  rw [e,abs_div,abs_of_pos p]
  have w := (norm_le_pi_norm (phase 1 f z.1 z.2) i).trans (hc z hz)
  rw [Real.norm_eq_abs] at w
  apply (div_lt_iff₀ p).mpr
  rw [show Real.pi * b = |c| + 1 from mul_div_cancel₀ _ Real.pi_pos.ne']
  linarith [le_abs_self c]
end Gravity.GraphRank
