module
public import Gravity.ClockLegendreSeries
public import Gravity.ClockCurvedIntegral

/-! Taking velocity degree by scaling. The parameter derivatives
commute with the spatial-jet and velocity variations. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : ℝ × E → ℝ} {s : ℝ} {x : E}

def dt (F : ℝ × E → ℝ) (p : ℝ × E) := fderiv ℝ F p (1,0)
def dx (F : ℝ × E → ℝ) (u : E) (p : ℝ × E) := fderiv ℝ F p (0,u)
def stage (n : ℕ) (F : ℝ × E → ℝ) := dt^[n] F

theorem smoothDt {p : ℝ × E} (a : ContDiffAt ℝ ∞ F p) :
    ContDiffAt ℝ ∞ (dt F) p :=
  (a.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem smoothDx {p : ℝ × E} (a : ContDiffAt ℝ ∞ F p) (u : E) :
    ContDiffAt ℝ ∞ (dx F u) p :=
  (a.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem stageSucc (n : ℕ) (F : ℝ × E → ℝ) : stage (n+1) F = dt (stage n F) :=
  Function.iterate_succ_apply' _ _ _

theorem smoothStage {p : ℝ × E} (a : ContDiffAt ℝ ∞ F p) (n : ℕ) :
    ContDiffAt ℝ ∞ (stage n F) p := by
  induction n with
  | zero => exact a
  | succ n ih => rw [stageSucc]; exact smoothDt ih

theorem sliceDt (a : DifferentiableAt ℝ F (s,x)) :
    HasDerivAt (fun t => F (t,x)) (dt F (s,x)) s :=
  a.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id' s).prodMk (hasDerivAt_const s x))

theorem stageEq (a : ContDiffAt ℝ ∞ F (s,x)) (n : ℕ) :
    stage n F (s,x) = iteratedDeriv n (fun t => F (t,x)) s := by
  induction n generalizing F with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ n ih =>
    rw [iteratedDeriv_succ',stage,Function.iterate_succ_apply]
    refine (ih (smoothDt a)).trans (EventuallyEq.iteratedDeriv_eq n ?_)
    have t : Tendsto (fun r => (r,x)) (𝓝 s) (𝓝 (s,x)) :=
      continuousAt_id.prodMk_nhds continuousAt_const
    filter_upwards [t.eventually ((a.of_le (show 1 ≤ ∞ by simp)).eventually (by simp))] with r ar
    exact (sliceDt (ar.differentiableAt one_ne_zero)).deriv.symm

theorem commuteAt {p : ℝ × E} (a : ContDiffAt ℝ 2 F p) (u : E) :
    dt (dx F u) p = dx (dt F) u p := by
  have d := (a.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  unfold dt dx
  rw [(d.hasFDerivAt.clm_apply (hasFDerivAt_const _ _)).fderiv,
    (d.hasFDerivAt.clm_apply (hasFDerivAt_const _ _)).fderiv]
  simp
  exact a.isSymmSndFDerivAt (by simp) _ _

theorem commuteStage {p : ℝ × E} (a : ContDiffAt ℝ ∞ F p) (n : ℕ) (u : E) :
    stage n (dx F u) =ᶠ[𝓝 p] dx (stage n F) u := by
  induction n with
  | zero => exact EventuallyEq.rfl
  | succ n ih =>
    rw [stageSucc,stageSucc]
    filter_upwards [ih.fderiv (𝕜 := ℝ),((smoothStage a n).of_le
      (show 2 ≤ ∞ by simp)).eventually (by simp)] with q h reg
    exact (congrArg (fun l : ℝ × E →L[ℝ] ℝ => l (1,0)) h).trans (commuteAt reg u)

end Gravity.ClockRecursion
