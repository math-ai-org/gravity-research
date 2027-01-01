module
public import Gravity.ClockDegreeIntegral

/-! Two powers of the velocity scale separate the variations. This
identity applies before any assumption about the degree of the density. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : ℝ × E → ℝ} {s : ℝ} {x : E}

def slice (F : ℝ × E → ℝ) (k : ℕ) (x : E) := stage k F (0,x)

theorem sliceSmooth (a : ContDiffAt ℝ ∞ F (0,x)) (k : ℕ) :
    ContDiffAt ℝ ∞ (slice F k) x :=
  (smoothStage a k).comp x (contDiffAt_const.prodMk contDiffAt_id)

theorem sliceRate (a : ContDiffAt ℝ ∞ F (0,x)) (k : ℕ) (u : E) :
    iteratedDeriv k (fun t => dx F u (t,x)) 0 = fderiv ℝ (slice F k) x u := by
  have d := ((smoothStage a k).differentiableAt (by simp)).hasFDerivAt
  have eq := d.comp (f := fun y : E => ((0:ℝ),y)) x
    ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id (𝕜 := ℝ) x))
  rw [← stageEq (smoothDx a u),(commuteStage a k u).eq_of_nhds]
  exact congrArg (fun l : E →L[ℝ] ℝ => l u) eq.fderiv.symm

def law (F : ℝ × E → ℝ) (x u v : E) (t : ℝ) :=
  t^2 * dx F u (t,x) - dx F v (t,x)

theorem degreeLaw (a : ContDiffAt ℝ ∞ F (0,x)) (k : ℕ) (u v : E) :
    iteratedDeriv k (law F x u v) 0 =
      k.choose 2 * 2 * fderiv ℝ (slice F (k-2)) x u - fderiv ℝ (slice F k) x v := by
  have h (w : E) : ContDiffAt ℝ k (fun t => dx F w (t,x)) 0 :=
    ((smoothDx a w).comp 0 (contDiffAt_id.prodMk contDiffAt_const)).of_le (by simp)
  have g : ContDiffAt ℝ k (fun t : ℝ => t^2) 0 := by fun_prop
  unfold law
  rw [iteratedDeriv_fun_sub (g.mul (h u)) (h v),sliceRate a,
    iteratedDeriv_fun_mul g (h u)]
  congr 1
  simp only [iteratedDeriv_fun_pow_zero,apply_ite Nat.cast,Nat.cast_zero,ite_mul,mul_ite,mul_zero,zero_mul,Finset.sum_ite_eq',
    Finset.mem_range,sliceRate a]
  split
  · norm_num [Nat.factorial]
  rename_i e
  rw [Nat.choose_eq_zero_of_lt (by omega : k < 2)]
  simp

theorem degreeZero (a : ContDiffAt ℝ ∞ F (0,x)) (k : ℕ) (u v : E)
    (lower : ∀ i < k, fderiv ℝ (slice F i) x = 0) :
    iteratedDeriv k (law F x u v) 0 = -fderiv ℝ (slice F k) x v := by
  rw [degreeLaw a]
  by_cases h : k < 2
  · simp [Nat.choose_eq_zero_of_lt h]
  simp [lower (k-2) (by omega)]

end Gravity.ClockRecursion
