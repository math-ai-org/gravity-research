module
public import Gravity.ClockDecode
public import Gravity.SpinContinuum

/-! Identify the expectation flow in the symbol transport with the
Hamiltonian trajectory of the physical chart, also away from its origin. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockDecode
open Set Filter Topology ClockBoson SpinRows SpinWave SpinFourier ClockSymbol ClockPackets
open scoped ComplexConjugate ComplexInnerProductSpace
variable {σ ι P : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι]
  [TopologicalSpace P] (W : Device σ ι P)

open SpinChart SpinSymbol SpinRealization Metric

omit [DecidableEq ι] in
theorem smooth (f : Test ι) (c : ι → ι → ι → ℝ) : ContDiff ℝ 1 (velocity c f) := by
  refine (contDiff_piLp 2).mpr fun i => ?_
  have d : ContDiff ℝ 1 (fderiv ℝ f) := (f.smooth 2).fderiv_right (by norm_num)
  have l : ContDiff ℝ 1 (fun x : Space ι => direction c (fun j => x j) i) := by
    refine (contDiff_piLp 2).mpr fun k => ?_
    change ContDiff ℝ 1 (fun x : Space ι => ∑ j, c k i j * x j)
    have p (j : ι) : ContDiff ℝ 1 (fun x : Space ι => x j) := (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
    fun_prop
  exact Complex.reCLM.contDiff.comp (d.clm_apply l)

theorem orbit (x : Space ι) (t : ℝ) :
    HasDerivAt (fun r => W.X r x) (velocity (scaled W.n W.c) W.H (W.X t x)) t := by
  have d0 : HasDerivAt (fun r => W.X r (W.X t x)) (velocity (scaled W.n W.c) W.H (W.X t x))
      (t-t) := by rw [sub_self]; exact W.velocityAtZero _
  have d := d0.scomp (h := fun r => r-t) t ((hasDerivAt_id' t).sub_const t)
  simpa only [Function.comp_def,← W.group,sub_add_cancel,one_smul] using! d

theorem follows {T : Slab} (y : ℝ → Space ι)
    (dy : ∀ t ∈ T.closed, ∀ i, HasDerivAt (fun r => y r i)
      (velocity (scaled W.n W.c) W.H (y t) i) t) (t : ℝ) (ht : t ∈ T.closed) :
    W.X t (y 0) = y t := by
  let v := velocity (scaled W.n W.c) W.H
  let z := fun r => W.X r (y 0)
  have d (s : ℝ) (h : s ∈ T.closed) : HasDerivAt y (v (y s)) s := by
    have a : HasDerivAt (fun r i => y r i) (fun i => v (y s) i) s :=
      hasDerivAt_pi.mpr (dy s h)
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s a
  have c : ContinuousOn y T.closed := fun s h => (d s h).continuousAt.continuousWithinAt
  have cz : ContinuousOn z T.closed := fun s _ => (orbit W _ s).continuousAt.continuousWithinAt
  obtain ⟨r,h⟩ := isCompact_Icc.exists_bound_of_continuousOn c
  obtain ⟨p,k⟩ := isCompact_Icc.exists_bound_of_continuousOn cz
  obtain ⟨K,b⟩ := (smooth W.H (scaled W.n W.c)).contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0 : Space ι) (max r p)) (isCompact_closedBall _ _)
  have e := SpinDynamics.both (F := z - y) (G := fun s => v (z s) - v (y s))
    K.coe_nonneg (fun s hs => (orbit W _ s).sub (d s hs)) (fun s hs => by
      have u : z s ∈ closedBall (0 : Space ι) (max r p) := by
        simpa [mem_closedBall] using (k s hs).trans (le_max_right r p)
      have w : y s ∈ closedBall (0 : Space ι) (max r p) := by
        simpa [mem_closedBall] using (h s hs).trans (le_max_left r p)
      simpa only [dist_eq_norm,Pi.sub_apply] using b.dist_le_mul _ u _ w) t ht
  simpa [z,W.start,sub_eq_zero] using e

variable {τ V : Type} [Fintype τ] [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}
  {C : Chart V τ n} {R : Set V} {H : V → ℝ}
  (D : SpinContinuum.Device C R H) (A : Device σ (Fin D.m) P)

theorem trajectory (rows : A.n = n) (symbol : A.H = D.f) (law : LieLaw D.o 1 A.c)
    (regular : ∀ x ∈ R, ‖encode C x‖ < 1) (reg : SmoothNear R H)
    {T : Slab} {Z : ℝ → V} (sol : Trajectory C R H Z T) {t : ℝ} (ht : t ∈ T.closed) :
    A.X t (data D.o (row C (Z 0))) = data D.o (row C (Z t)) := by
  refine follows A (fun r => data D.o (row C (Z r))) ?_ t ht
  intro s hs i
  obtain ⟨m,v,d,k⟩ := sol s hs
  rw [rows,symbol]
  exact canonical C D.ho law d (regular _ m)
    ((reg _ m).self_of_nhds.differentiableAt (by simp)) k (D.rep _ m) i

end Gravity.ClockDecode
