module
public import Gravity.ClockFlowPrimitive
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! Smooth dependence at time zero by the inverse function theorem
on the space of paths. Subtracting the constant-path contribution
makes the derivative of the residual exactly the identity. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockFlow
open Filter Set Topology Metric
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {v : E → E} {X : ℝ → E → E}

def flat (x : E) : Paths E := ContinuousMap.const _ x

theorem pathLimit (q : Solves v X) (d : ContDiff ℝ ∞ v) (k : HasCompactSupport v) (x : E) :
    Tendsto (fun p : ℝ × E => arc q p.1 p.2) (𝓝 (0,x)) (𝓝 (flat x)) := by
  obtain ⟨C,b⟩ := k.exists_bound_of_continuous d.continuous
  have bound (p : Paths E) : ‖picard v p‖ ≤ ‖primitive (E := E)‖ * C := by
    apply (primitive.le_opNorm (TorusComposition.compose v p)).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply (ContinuousMap.norm_le _ ((norm_nonneg _).trans (b x))).mpr
    intro s
    rw [TorusComposition.value (fun _ => d.continuous.continuousAt)]
    exact b _
  have h : Tendsto (fun p : ℝ × E => arc q p.1 p.2 - flat p.2) (𝓝 (0,x)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (g := fun p => ‖p.1‖ * (‖primitive (E := E)‖ * C))
      (fun p => ?_) ?_
    · rw [flat,equation q d,norm_smul]
      exact mul_le_mul_of_nonneg_left (bound _) (norm_nonneg _)
    simpa using (show ContinuousAt (fun p : ℝ × E => ‖p.1‖ * (‖primitive (E := E)‖ * C))
      (0,x) from by fun_prop).tendsto
  have l : Tendsto (fun p : ℝ × E => flat p.2) (𝓝 (0,x)) (𝓝 (flat x)) :=
    ((ContinuousLinearMap.const ℝ Unit : E →L[ℝ] Paths E).continuous.comp
      continuous_snd).continuousAt.tendsto
  simpa using (h.add l)

def residual (v : E → E) (x : E) (p : ℝ × Paths E) :=
  p - p.1 • ((0:ℝ),picard v p.2 - picard v (flat x))

def target (v : E → E) (x : E) (p : ℝ × E) :=
  (p.1,flat p.2) + p.1 • ((0:ℝ),picard v (flat x))

theorem implicit (q : Solves v X) (d : ContDiff ℝ ∞ v) (x : E) (p : ℝ × E) :
    residual v x (p.1,arc q p.1 p.2) = target v x p := by
  apply Prod.ext
  · simp [residual,target]
  change arc q p.1 p.2 - p.1 • (picard v (arc q p.1 p.2) - picard v (flat x)) =
    flat p.2 + p.1 • picard v (flat x)
  rw [smul_sub,← equation q d]
  unfold flat
  abel

theorem identity (d : ContDiff ℝ ∞ v) (x : E) :
    HasFDerivAt (residual v x) (ContinuousLinearEquiv.refl ℝ (ℝ × Paths E) :
      (ℝ × Paths E) →L[ℝ] ℝ × Paths E) (0,flat x) := by
  have f : ContDiff ℝ ∞ (fun p : ℝ × Paths E => ((0:ℝ),picard v p.2 - picard v (flat x))) :=
    contDiff_const.prodMk (((smoothPicard d).comp contDiff_snd).sub contDiff_const)
  have a := (hasFDerivAt_id (𝕜 := ℝ) ((0:ℝ),flat x)).sub (hasFDerivAt_fst.smul
    ((f.differentiable (by simp)) (0,flat x)).hasFDerivAt)
  convert! a using 1
  ext p <;> simp

theorem atZero (q : Solves v X) (d : ContDiff ℝ ∞ v) (k : HasCompactSupport v) (x : E) :
    ContDiffAt ℝ ∞ (Function.uncurry X) (0,x) := by
  let a := ((0:ℝ),flat x)
  let b := ((0:ℝ),x)
  have r : ContDiffAt ℝ ∞ (residual v x) a :=
    contDiffAt_id.sub (contDiffAt_fst.smul (contDiffAt_const.prodMk
      (((smoothPicard d).contDiffAt.comp _ contDiffAt_snd).sub contDiffAt_const)))
  have h := identity d x
  have n : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let g := r.localInverse h n
  have inv : ContDiffAt ℝ ∞ g (target v x b) := by
    rw [show target v x b = residual v x a by simp [a,b,target,residual]]
    exact r.to_localInverse h n
  have c : ContDiff ℝ ∞ (flat (E := E)) :=
    (ContinuousLinearMap.const ℝ Unit : E →L[ℝ] Paths E).contDiff
  have u : ContDiff ℝ ∞ (target v x) :=
    (contDiff_fst.prodMk (c.comp contDiff_snd)).add (contDiff_fst.smul contDiff_const)
  let last : Unit := ⟨1,zero_le_one,le_rfl⟩
  let ev : Paths E →L[ℝ] E := ContinuousMap.evalCLM ℝ last
  have l : ContDiffAt ℝ ∞ (fun p => ev (g (target v x p)).2) b :=
    ev.contDiff.contDiffAt.comp _ (inv.comp b u.contDiffAt).snd
  apply l.congr_of_eventuallyEq
  have z : Tendsto (fun p : ℝ × E => (p.1,arc q p.1 p.2)) (𝓝 b) (𝓝 a) :=
    continuousAt_fst.tendsto.prodMk_nhds (pathLimit q d k x)
  have e : ∀ᶠ p in 𝓝 a, g (residual v x p) = p :=
    (r.hasStrictFDerivAt h n).eventually_left_inverse
  filter_upwards [z.eventually e] with p hp
  rw [implicit q d] at hp
  rw [hp]
  change X p.1 p.2 = X (p.1 * 1) p.2
  rw [mul_one]

end Gravity.ClockFlow
