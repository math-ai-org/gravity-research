module
public import Gravity.TorusEmbedding

/-! A cosine and sine at ±k transform into one another under a spatial
derivative. In weighted coordinates the map H^{s+1} → H^s is bounded.
The convention cos(k·x) − sin(k·x) gives the same derivative signs. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusGradient
open TorusModes TorusEmbedding
open scoped RealInnerProductSpace Real

def reverse : Label ≃ Label where
  toFun j := (-j.1,j.2)
  invFun j := (-j.1,j.2)
  left_inv j := by simp
  right_inv j := by simp

def flip : H →L[ℝ] H :=
  let f (x : H) : H :=
    ⟨fun j => x (reverse j),memℓp_gen (reverse.summable_iff.mpr
      ((lp.memℓp x).summable (by norm_num)))⟩
  let g : H →ₗ[ℝ] H := {
    toFun := f
    map_add' := fun _ _ => lp.ext (funext fun _ => rfl)
    map_smul' := fun _ _ => lp.ext (funext fun _ => rfl) }
  g.mkContinuous 1 fun x => by
    rw [one_mul]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,lp.inner_eq_tsum,lp.inner_eq_tsum]
    exact (reverse.tsum_eq (fun j => ⟪x j,x j⟫)).le

theorem lookup (x : H) (j : Label) : flip x j = x (reverse j) := rfl

theorem isometry (x : H) : ‖flip x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,lp.inner_eq_tsum,lp.inner_eq_tsum]
  exact reverse.tsum_eq (fun j => ⟪x j,x j⟫)

def unit := 2 * π * (1/48 : ℝ)
def component (i : Fin 3) (j : Label) := unit * wave j i

theorem unitPos : 0 < unit := by unfold unit; positivity

theorem reflect (j : Label) : wave (reverse j) = -wave j := by
  refine PiLp.ext (fun _ => Int.cast_neg _)

theorem bound (i : Fin 3) (j : Label) : |component i j| ≤ frequency j := by
  rw [component,abs_mul,abs_of_pos unitPos,← Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le _ _) unitPos.le

theorem symbolSquare (j : Label) : ∑ i, (component i j)^2 = frequency j ^ 2 := by
  simp only [component,mul_pow,← Finset.mul_sum,frequency,EuclideanSpace.norm_sq_eq,
    Real.norm_eq_abs,sq_abs,unit]

theorem factorBound (j : Label) : frequency j ≤ factor 1 j := by
  rw [factor,pow_one,weight]
  exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)

def ratio (i : Fin 3) (j : Label) := component i j / factor 1 j

theorem ratioBound (i : Fin 3) (j : Label) : |ratio i j| ≤ 1 := by
  rw [ratio,abs_div,abs_of_pos (pos _ _)]
  exact (div_le_one (pos _ _)).mpr ((bound i j).trans (factorBound j))

def gradient (i : Fin 3) := (multiplier (ratio i) (ratioBound i)).comp flip

theorem coeff (i : Fin 3) (x : H) (j : Label) :
    gradient i x j = ratio i j * x (reverse j) := rfl

theorem commutes (i : Fin 3) (m : ℕ) (x : H) :
    gradient i (cut m x) = cut m (gradient i x) := by
  refine lp.ext (funext fun j => ?_)
  rw [coeff,cut,applyMul,applyMul,coeff,show symbol m (reverse j) = symbol m j from even m j]
  ring

theorem opposite (i : Fin 3) (j : Label) : ratio i (reverse j) = -ratio i j := by
  simp [ratio,component,factor,weight,frequency,reflect,neg_div]

theorem skew (i : Fin 3) (x y : H) : ⟪gradient i x,y⟫ = -⟪x,gradient i y⟫ := by
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum,← tsum_neg,← reverse.tsum_eq (fun j =>
    ⟪gradient i x j,y j⟫)]
  refine tsum_congr fun j => ?_
  simp only [Real.inner_apply,coeff,opposite,show reverse (reverse j) = j by
    change (- -j.1,j.2) = j; simp]
  ring

theorem normalized (j : Label) : (factor 1 j)⁻¹ ^ 2 + ∑ i, ratio i j ^ 2 = 1 := by
  simp only [ratio,div_pow,← Finset.sum_div,symbolSquare,inv_pow, factor,pow_one,weight,
    Real.sq_sqrt (by positivity : (0:ℝ) ≤ 1 + frequency j ^ 2)]
  field_simp


theorem graphPair (x y : H) :
    ⟪lower 1 x,lower 1 y⟫ + ∑ i, ⟪gradient i x,gradient i y⟫ = ⟪x,y⟫ := by
  have d (i : Fin 3) : HasSum (fun j => ratio i j ^ 2 * (x j * y j))
      ⟪gradient i x,gradient i y⟫ := by
    apply (reverse.hasSum_iff.mpr
      (lp.hasSum_inner (𝕜 := ℝ) (gradient i x) (gradient i y))).congr_fun
    intro j
    simp only [Function.comp_apply,Real.inner_apply,coeff,opposite,
      show reverse (reverse j) = j by change (- -j.1,j.2) = j; simp]
    ring
  have e := (lp.hasSum_inner (𝕜 := ℝ) (lower 1 x) (lower 1 y)).add
    (hasSum_sum (s := Finset.univ) (fun i _ => d i))
  refine (e.congr_fun ?_).unique (lp.hasSum_inner (𝕜 := ℝ) x y)
  intro j
  simp only [lower,applyMul,Real.inner_apply,← Finset.sum_mul]
  linear_combination -(x j * y j) * normalized j

theorem graph (x : H) :
    ‖lower 1 x‖^2 + ∑ i, ‖gradient i x‖^2 = ‖x‖^2 := by
  simpa only [real_inner_self_eq_norm_sq] using graphPair x x

theorem preserved {x u : ℝ → H} {t : ℝ} {z : H} (h : HasDerivAt x z t)
    (i : Fin 3) (m : ℕ) (eq : ∀ a, u a = gradient i (cut m (x a))) :
    HasDerivAt u (cut m (gradient i z)) t := by
  rw [funext eq,← commutes]
  exact (gradient i).hasFDerivAt.comp_hasDerivAt t
    ((cut m).hasFDerivAt.comp_hasDerivAt t h)

def derivative (i : Fin 3) (m : ℕ) (x : H) :=
  extend m (fun j => component i j.val * cut m x (reverse j.val))

theorem derivativeCoeff (i : Fin 3) (m : ℕ) (x : H) (j : Label) :
    derivative i m x j = component i j * symbol m j * x (reverse j) := by
  by_cases h : j ∈ low m
  · rw [derivative,get m _ ⟨j,h⟩,cut,applyMul,← mul_assoc]
    simp [show symbol m (reverse j) = symbol m j from even m j]
  · simp [derivative,outside _ _ _ h,stop h]

theorem filtered (i : Fin 3) (m : ℕ) (x : H) :
    derivative i m (lower 1 x) = cut m (gradient i x) := by
  refine lp.ext (funext fun j => ?_)
  rw [derivativeCoeff,cut,applyMul,coeff,lower,applyMul,ratio,
    show factor 1 (reverse j) = factor 1 j by simp [factor,weight,frequency,reflect]]
  ring

theorem byParts (i : Fin 3) (m : ℕ) (x y : H) :
    ⟪derivative i m x,y⟫ = -⟪x,derivative i m y⟫ := by
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum,← tsum_neg,← reverse.tsum_eq (fun j =>
    ⟪derivative i m x j,y j⟫)]
  refine tsum_congr fun j => ?_
  simp only [Real.inner_apply,derivativeCoeff,component,reflect,PiLp.neg_apply,
    show symbol m (reverse j) = symbol m j from even m j,
    show reverse (reverse j) = j by change (- -j.1,j.2) = j; simp]
  ring

theorem scale (i : Fin 3) (m : ℕ) (j : Label) :
    |component i j * symbol m j| ≤ 2*unit*m := by
  have hu := unitPos
  by_cases h : j ∈ low m
  · rw [abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) (symbolBound m j)).trans
      ((bound i j).trans ?_)
    have e : ‖wave j‖ < 2*(m:ℝ) := h
    change unit * ‖wave j‖ ≤ _
    linarith [mul_lt_mul_of_pos_left e hu]
  · rw [stop h,mul_zero,abs_zero]; positivity

theorem gradientBound (i : Fin 3) (m : ℕ) (x : H) :
    ‖derivative i m x‖ ≤ 2*unit*m*‖x‖ := by
  have hu := unitPos
  have e : ‖derivative i m x‖ ≤ ‖(2*unit*(m:ℝ)) • flip x‖ := by
    refine lp.norm_mono (by norm_num) fun j => ?_
    change ‖derivative i m x j‖ ≤ ‖(2*unit*(m:ℝ)) * x (reverse j)‖
    rw [derivativeCoeff,norm_mul,norm_mul (2*unit*(m:ℝ)),Real.norm_eq_abs,
      Real.norm_of_nonneg (by positivity : 0 ≤ 2*unit*(m:ℝ))]
    exact mul_le_mul_of_nonneg_right (scale i m j) (norm_nonneg _)
  rwa [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 2*unit*(m:ℝ)),isometry] at e
end Gravity.TorusGradient
