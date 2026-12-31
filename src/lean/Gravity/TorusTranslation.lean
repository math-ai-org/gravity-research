module
public import Gravity.TorusGraph

/-! Translations in normalized torus coordinates act by real rotations
on the two modes at k and -k. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusTranslation
open TorusModes TorusGradient TorusEmbedding TorusGraph SpinFourier SpinWave
open Filter ScalarLocalization
open scoped Topology RealInnerProductSpace

def phase (w : Patch) (j : Label) := scalar (wave j).ofLp (freq w)

theorem circle (w : Patch) (j : Label) : ‖phase w j‖ = 1 := by
  simp only [phase,scalar,angle,Complex.norm_exp_ofReal_mul_I]

theorem reflected (w : Patch) (j : Label) :
    phase w (reverse j) = starRingEnd ℂ (phase w j) := by
  rw [phase,reflect,phase,scalar,scalar,← Complex.exp_conj]
  simp [angle,Finset.sum_neg_distrib]

def rotate (w : Patch) : H →L[ℝ] H :=
  multiplier (fun j => (phase w j).re)
    (fun j => (Complex.abs_re_le_norm _).trans_eq (circle w j)) +
  (multiplier (fun j => (phase w j).im)
    (fun j => (Complex.abs_im_le_norm _).trans_eq (circle w j))).comp flip

theorem value (w : Patch) (x : H) (j : Label) :
    rotate w x j = (phase w j).re * x j + (phase w j).im * x (reverse j) := rfl

theorem pairNorm (w : Patch) (x : H) (j : Label) :
    (rotate w x j)^2 + (rotate w x (reverse j))^2 = (x j)^2 + (x (reverse j))^2 := by
  have h := congrArg (fun r : ℝ => r^2) (circle w j)
  simp only [Complex.sq_norm,Complex.normSq_apply,one_pow] at h
  simp only [value,reflected,Complex.conj_re,Complex.conj_im,
    show reverse (reverse j) = j by change (- -j.1,j.2) = j; simp]
  linear_combination ((x j)^2 + (x (reverse j))^2) * h

theorem normRotate (w : Patch) (x : H) : ‖rotate w x‖ = ‖x‖ := by
  have twice (u : H) : HasSum (fun j => (u j)^2 + (u (reverse j))^2) (‖u‖^2 + ‖u‖^2) := by
    have h : HasSum (fun j => (u j)^2) (‖u‖^2) := by
      simpa only [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs] using lp.hasSum_inner (𝕜 := ℝ) u u
    exact h.add (reverse.hasSum_iff.mpr h)
  have e := ((twice x).congr_fun (pairNorm w x)).unique (twice (rotate w x))
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)

theorem contPhase (j : Label) : Continuous (fun w => phase w j) := by
  unfold phase scalar angle freq
  fun_prop

theorem single (w : Patch) (j : Label) (a : ℝ) :
    rotate w (lp.single 2 j a) =
      (phase w j).re • lp.single 2 j a - (phase w j).im • lp.single 2 (reverse j) a := by
  have h : flip (lp.single 2 j a) = lp.single 2 (reverse j) a := by
    refine lp.ext (funext fun i => ?_)
    rw [lookup]
    by_cases hi : i = reverse j
    · subst i
      rw [show reverse (reverse j) = j by change (- -j.1,j.2) = j; simp]
      simp
    · rw [lp.single_apply_ne _ _ _ hi,lp.single_apply_ne _ _ _
        (show reverse i ≠ j from fun e => hi (reverse.eq_symm_apply.mpr e))]
  have e (c : Label → ℝ) (hc : ∀ i, |c i| ≤ 1) (k : Label) :
      multiplier c hc (lp.single 2 k a) = c k • lp.single 2 k a := by
    refine lp.ext (funext fun i => ?_)
    by_cases eq : i = k
    · subst i; rfl
    · simp [applyMul,lp.single_apply_ne _ _ _ eq]
  unfold rotate
  rw [show ∀ A B : H →L[ℝ] H, ∀ v, (A + B) v = A v + B v from fun _ _ _ => rfl,
    ContinuousLinearMap.comp_apply]
  rw [h,e,e,reflected,Complex.conj_im,neg_smul,sub_eq_add_neg]

theorem contRotate (x : H) : Continuous (fun w => rotate w x) := by
  let a (t : Finset Label) : H := ∑ i ∈ t, lp.single 2 i (x i)
  have conv : TendstoUniformly (fun t w => rotate w (a t)) (fun w => rotate w x) atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp (lp.hasSum_single (by norm_num) x) ε hε] with t ht
    intro w
    rw [dist_comm,dist_eq_norm,← map_sub,normRotate,← dist_eq_norm]
    exact ht
  refine conv.continuous (Eventually.frequently (Eventually.of_forall fun t => ?_))
  simp only [a,map_sum,single]
  exact continuous_finsetSum _ fun i _ =>
    ((contPhase i).re.smul continuous_const).sub ((contPhase i).im.smul continuous_const)

def translate (w : Patch) := diagonal (rotate w) (fun x => (normRotate w x).le)

theorem apply (w : Patch) (x : G) (a : Slot) : translate w x a = rotate w (x a) := rfl

theorem iso (w : Patch) (x : G) : ‖translate w x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun a _ => congrArg (fun r : ℝ => r^2) (normRotate w (x a))

theorem cont (x : G) : Continuous (fun w => translate w x) :=
  (PiLp.continuous_toLp 2 (fun _ : Slot => H)).comp (continuous_pi fun i => contRotate (x i))

end Gravity.TorusTranslation
