module
public import Gravity.ClockSample

/-! Estimates independent of the number of nodes or retained test modes. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockQuadratureTime
open Set Filter Topology MeasureTheory
open Matrix
open ClockBoson hiding energy
open scoped ComplexConjugate ComplexInnerProductSpace Matrix
variable {α κ : Type} [Fintype α] [Fintype κ] {a b : ℝ}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
open ClockHilbert ClockCutoff


theorem subseries {ι : Type} (e : κ ↪ ι) {f : ι → ℝ} (s : Summable f)
    (pos : ∀ i, 0 ≤ f i) : ∑ i, f (e i) ≤ ∑' i, f i := by
  rw [← Finset.sum_map]
  exact s.sum_le_tsum _ (fun i _ => pos i)

theorem bounded (d : Nodes a b) (e : κ ↪ Mode × α) (B : F →L[ℂ] F)
    (x y : Mode × α → ℝ → F) {C : ℝ}
    (hx : ∀ i t, t ∈ Icc a b → ‖x i t‖ ≤ C * ratio i.1)
    (hy : ∀ i t, t ∈ Icc a b → ‖y i t‖ ≤ C * ratio i.1) :
    energy (fun i => B (vector d (x ∘ e) i + vector d (y ∘ e) i)) ≤
      (measure a b).real univ * ((‖B‖*(2*C))^2 * ∑' i : Mode × α, ratio i.1^2) := by
  let z := fun k t => B (x (e k) t + y (e k) t)
  have eq : (fun i => B (vector d (x ∘ e) i + vector d (y ∘ e) i)) = vector d z := by
    funext i
    simp only [vector,z,Function.comp_apply,← smul_add,map_smul]
  rw [eq,energyEq,← d.total,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (d.nonneg j)
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (subseries e (components α) fun _ => sq_nonneg _) (sq_nonneg _))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  rw [← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  unfold z
  refine (B.le_opNorm _).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (norm_add_le _ _).trans (by
    linarith [hx (e k) _ (d.inside j),hy (e k) _ (d.inside j)])

variable {ι : ℕ → Type} [∀ M, Fintype (ι M)]

theorem sampledLimit (hab : a ≤ b) (d : ℕ → Nodes a b) (e : ∀ M, ι M ↪ Mode × α)
    (x : ℕ → Mode × α → ℝ → F) (y : Mode × α → ℝ → F) {C : ℝ}
    (cx : ∀ M i, ContinuousOn (x M i) (Icc a b))
    (cy : ∀ i, ContinuousOn (y i) (Icc a b))
    (strong : ∀ i t, t ∈ Icc a b → Tendsto (fun M => x M i t) atTop (𝓝 (y i t)))
    (growth : ∀ M i t, t ∈ Icc a b → ‖x M i t‖ ≤ C * ratio i.1)
    (eq : ∀ M, exactOn (d M) (fun t => ∑ i, ‖x M (e M i) t - y (e M i) t‖^2)) :
    Tendsto (fun M => energy (fun i =>
      vector (d M) (x M ∘ e M) i - vector (d M) (y ∘ e M) i)) atTop (𝓝 0) := by
  have reg (M : ℕ) (i : Mode × α) :
      Integrable (fun t => ‖x M i t - y i t‖^2) (measure a b) :=
    integrable (((cx M i).sub (cy i)).norm.pow 2)
  have h := integrated (measure a b) x y C (fun M i => (reg M i).aestronglyMeasurable)
    (fun i => (support hab).mono (strong i))
    (fun i => (support hab).mono (fun t ht M => growth M i t ht))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun M => Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_
  intro M
  refine (difference (d M) (x M ∘ e M) (y ∘ e M) (eq M)).trans_le ?_
  simp only [Function.comp_apply]
  rw [integral_finsetSum _ (fun k _ => reg M (e M k))]
  refine subseries (f := fun i => ∫ t, ‖x M i t - y i t‖^2 ∂measure a b)
    (e M) ?_ (fun i => integral_nonneg fun _ => sq_nonneg _)
  apply Summable.of_norm_bounded (((components α).mul_left ((2*C)^2)).mul_left
    ((measure a b).real univ))
  intro i
  have dom : ∀ᵐ t ∂measure a b, ‖‖x M i t - y i t‖^2‖ ≤ (2*C)^2 * ratio i.1^2 := by
    filter_upwards [support hab] with t ht
    have lim := le_of_tendsto (strong i t ht).norm (Eventually.of_forall fun n => growth n i t ht)
    rw [Real.norm_of_nonneg (sq_nonneg _),← mul_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    linarith [norm_sub_le (x M i t) (y i t),growth M i t ht]
  simpa only [integral_const,smul_eq_mul] using
    norm_integral_le_of_norm_le (integrable_const _) dom

end Gravity.ClockQuadratureTime
