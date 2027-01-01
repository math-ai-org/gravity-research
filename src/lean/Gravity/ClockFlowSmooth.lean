module
public import Gravity.ClockFlowInverse

/-! Uniform short-time regularity on the compact support extends
to arbitrary times by composition of the autonomous flow. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockFlow
open Filter Set Topology Metric
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {v : E → E} {X : ℝ → E → E}

variable (q : Solves v X) (d : ContDiff ℝ ∞ v) (k : HasCompactSupport v)
include q d k

theorem short (n : ℕ) : ∀ᶠ t in 𝓝 (0:ℝ), ContDiff ℝ n (X t) := by
  have r := k.eventually_forall_of_forall_eventually (x₀ := (0:ℝ))
    (P := fun t x => ContDiffAt ℝ n (Function.uncurry X) (t,x))
    (fun x _ => ((atZero q d k x).of_le (show (n:WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp))
  filter_upwards [r] with t ht
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases h : x ∈ tsupport v
  · exact (ht x h).comp x (contDiffAt_const.prodMk contDiffAt_id)
  exact contDiffAt_id.congr_of_eventuallyEq (((isClosed_tsupport v).isOpen_compl.eventually_mem h).mono
    fun _ l => q.fixed d t (image_eq_zero_of_notMem_tsupport l))

theorem spatial (t : ℝ) : ContDiff ℝ ∞ (X t) := by
  apply contDiff_infty.mpr
  intro n
  have a : Tendsto (fun m : ℕ => t / (m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨m,dm,hm⟩ := ((a.eventually (short q d k n)).and (eventually_gt_atTop 0)).exists
  have b (j : ℕ) : ContDiff ℝ n (X (j*(t / (m:ℝ)))) := by
    induction j with
    | zero => simpa [funext q.start] using! (contDiff_id (𝕜 := ℝ) (E := E) (n := n))
    | succ j ih =>
      rw [Nat.cast_succ,add_mul,one_mul,show X (j*(t / (m:ℝ)) + t/(m:ℝ)) =
        X (j*(t/(m:ℝ))) ∘ X (t/(m:ℝ)) from funext (q.group d _ _)]
      exact ih.comp dm
  have e : (m:ℝ)*(t / (m:ℝ)) = t := by
    have h : (m:ℝ) ≠ 0 := by positivity
    field_simp
  simpa only [e] using b m

theorem smooth : ContDiff ℝ ∞ (Function.uncurry X) := by
  apply contDiff_iff_contDiffAt.mpr
  rintro ⟨t,x⟩
  let f := fun p : ℝ × E => (p.1-t,X t p.2)
  have a : ContDiff ℝ ∞ f :=
    (contDiff_fst.sub contDiff_const).prodMk ((spatial q d k t).comp contDiff_snd)
  have b : ContDiffAt ℝ ∞ (Function.uncurry X) (f (t,x)) := by
    simpa [f] using atZero q d k (X t x)
  have e : Function.uncurry X ∘ f = Function.uncurry X := by
    funext p
    simp [f,Function.uncurry,← q.group d]
  simpa only [e] using b.comp (t,x) a.contDiffAt

end Gravity.ClockFlow
