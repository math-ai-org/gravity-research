module
public import Gravity.SpinLogical

/-! The two-dimensional rotation in Appendix C. The error estimate only
uses the action of the generator on two input vectors. -/
noncomputable section
@[expose] public section
namespace Gravity.SpinRotation
open SpinLogical SpinWave SpinRows Real Set
open scoped ComplexInnerProductSpace

variable {α E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]

theorem duhamel {D : Op E} (h : star D = -D) (x y : E) :
    ‖flow D (π/2) x - y‖ ≤ (‖D x - y‖ + ‖D y + x‖) * (π/2) := by
  let F := fun s : ℝ => flow D (π/2-s) (cos s • x + sin s • y)
  let G := fun s : ℝ => flow D (π/2-s) ((-cos s) • (D x - y) + (-sin s) • (D y + x))
  have ode (s : ℝ) : HasDerivAt F (G s) s := by
    have first : HasDerivAt (fun u => flow D (π/2-u)) (-(flow D (π/2-s)*D)) s := by
      simpa [Function.comp_def] using (right D (π/2-s)).scomp s ((hasDerivAt_id' s).const_sub (π/2))
    have a := (Real.hasDerivAt_cos s).fun_smul (evalDeriv first x)
    have b := (Real.hasDerivAt_sin s).fun_smul (evalDeriv first y)
    have ax : (-(flow D (π/2-s)*D)) x = -(flow D (π/2-s) (D x)) := rfl
    have ay : (-(flow D (π/2-s)*D)) y = -(flow D (π/2-s) (D y)) := rfl
    unfold F G
    have sm (A : Op E) (r : ℝ) (z : E) : A (r • z) = r • A z :=
      (A.restrictScalars ℝ).map_smul r z
    simp_rw [map_add,sm]
    convert a.add b using 1
    simp only [ax,ay,map_sub,map_add,smul_add,neg_smul,smul_sub,smul_neg]
    abel
  have bound (s : ℝ) (_ : s ∈ Ico 0 (π/2)) : ‖G s‖ ≤ ‖D x - y‖ + ‖D y + x‖ := by
    unfold G
    rw [SpinWave.isometry h]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul,norm_neg,Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (abs_cos_le_one _)
    · rw [norm_smul,norm_neg,Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (abs_sin_le_one _)
  have est := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s _ => (ode s).hasDerivWithinAt) bound (π/2) ⟨by positivity,le_rfl⟩
  rw [norm_sub_rev] at est
  simpa [F,flow] using est

variable [Fintype α]

omit [CompleteSpace E] in
def product (u : Row α) (v : E) : Register α E := WithLp.toLp 2 fun i => u i • v

omit [CompleteSpace E] in
theorem productNorm (u : Row α) (v : E) : ‖product u v‖ = ‖u‖ * ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [PiLp.norm_sq_eq_of_L2,mul_pow,PiLp.norm_sq_eq_of_L2,Finset.sum_mul]
  simp [product,norm_smul,mul_pow]

omit [CompleteSpace E] in
def start (u : Row α) (hu : ‖u‖ = 1) : E →ₗᵢ[ℂ] Register α E where
  toFun := product u
  map_add' := fun _ _ => PiLp.ext fun _ => smul_add _ _ _
  map_smul' := fun _ _ => PiLp.ext fun _ => smul_comm _ _ _
  norm_map' := fun v => by change ‖product u v‖ = _; rw [productNorm,hu,one_mul]

def rotate (D : Op (Register α E)) (h : star D = -D)
    (u : Row α) (hu : ‖u‖ = 1) : E →ₗᵢ[ℂ] Register α E where
  toLinearMap := (flow D (π/2)).toLinearMap.comp (start u hu).toLinearMap
  norm_map' := fun v => (SpinWave.isometry h _ (start u hu v)).trans ((start u hu).norm_map v)

variable [FiniteDimensional ℂ E]

def block (K : α → α → Op E) : Op (Register α E) :=
  LinearMap.toContinuousLinearMap {
    toFun x := WithLp.toLp 2 fun i => ∑ j, K i j (x j)
    map_add' := by
      intro x y
      exact PiLp.ext fun i => by
        change ∑ j, K i j (x j + y j) = (∑ j, K i j (x j)) + (∑ j, K i j (y j))
        simp [Finset.sum_add_distrib]
    map_smul' := by
      intro c x
      exact PiLp.ext fun i => by
        change ∑ j, K i j (c • x j) = c • ∑ j, K i j (x j)
        simp [Finset.smul_sum] }

omit [CompleteSpace E] in
theorem component (K : α → α → Op E) (x : Register α E) (i : α) :
    block K x i = ∑ j, K i j (x j) := rfl

theorem skew (K : α → α → Op E) (h : ∀ i j, star (K i j) = -K j i) :
    star (block K) = -block K := by
  symm
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  change ⟪-(block K x), y⟫ = _
  rw [inner_neg_left]
  simp only [PiLp.inner_apply,component,sum_inner,inner_sum]
  rw [Finset.sum_comm,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.star_eq_adjoint,h]
  change -⟪x j, -(K j i (y i))⟫ = ⟪x j, K j i (y i)⟫
  rw [inner_neg_right,neg_neg]


open scoped ComplexConjugate

def plane (u w : Row α) (i j : α) : ℂ :=
  w i * conj (u j) - u i * conj (w j)

theorem planeAction (u w z : Row α) (i : α) :
    (∑ j, plane u w i j * z j) = w i * ⟪u,z⟫ - u i * ⟪w,z⟫ := by
  simp only [PiLp.inner_apply,RCLike.inner_apply,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  change plane u w i j * z j = w i * (z j * conj (u j)) - u i * (z j * conj (w j))
  unfold plane
  ring

omit [CompleteSpace E] [FiniteDimensional ℂ E] [InnerProductSpace ℂ E] in
theorem normBound (z : Register α E) : ‖z‖ ≤ ∑ i, ‖z i‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => norm_nonneg _

omit [CompleteSpace E] in
theorem onProduct (K : α → α → Op E) (k : α → α → ℂ) (v : E) (u w : Row α)
    (hu : ‖u‖ = 1) (h : ∀ i, ∑ j, k i j * u j = w i) :
    ‖block K (product u v) - product w v‖ ≤ ∑ i, ∑ j, ‖K i j v - k i j • v‖ := by
  refine (normBound _).trans (Finset.sum_le_sum fun i _ => ?_)
  change ‖block K (product u v) i - w i • v‖ ≤ _
  rw [component,← h i,Finset.sum_smul,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  change ‖K i j (u j • v) - (k i j * u j) • v‖ ≤ _
  rw [map_smul,mul_comm,mul_smul,← smul_sub,norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) ((PiLp.norm_apply_le _ j).trans_eq hu)

theorem deviation (K : α → α → Op E) (hk : ∀ i j, star (K i j) = -K j i)
    (v : E) (u w : Row α) (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (orth : ⟪u,w⟫ = 0) :
    ‖rotate (block K) (skew K hk) u hu v - product w v‖ ≤
      π * ∑ i, ∑ j, ‖K i j v - plane u w i j • v‖ := by
  have o : ⟪w,u⟫ = 0 := by rw [← inner_conj_symm,orth,map_zero]
  have a := onProduct K (plane u w) v u w hu fun i => by
    simp [planeAction,inner_self_eq_norm_sq_to_K,hu,o]
  have b := onProduct K (plane u w) v w (-u) hw fun i => by
    simp [planeAction,inner_self_eq_norm_sq_to_K,hw,orth]
  have e : product (-u) v = -product u v := PiLp.ext fun _ => neg_smul _ _
  rw [e,sub_neg_eq_add] at b
  exact (duhamel (skew K hk) (product u v) (product w v)).trans
    ((mul_le_mul_of_nonneg_right (add_le_add a b) (by positivity : 0 ≤ π/2)).trans_eq (by ring))

end Gravity.SpinRotation
