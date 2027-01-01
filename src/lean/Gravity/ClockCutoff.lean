module
public import Gravity.TorusSummability
public import Gravity.ClockHilbert
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The two-derivative inclusion on the three-torus. For the two pulse
families and their time derivatives the finite component index is arbitrary. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockCutoff
open TorusModes TorusSummability Filter Topology MeasureTheory

abbrev Mode := Fin 3 → ℤ

def decay (i : ℤ) := 1 / (offset i) ^ (4/3 : ℝ)

theorem series : Summable (fun k : Mode => decay (k 0) * (decay (k 1) * decay (k 2))) := by
  have s : Summable decay := by
    unfold decay
    simpa [offset] using
      (Real.summable_one_div_int_add_rpow (1/2) (4/3)).mpr (by norm_num)
  have p : 0 ≤ decay := fun i => by
    change 0 ≤ 1 / (offset i) ^ (4/3 : ℝ)
    have := offsetPos i
    positivity
  have a : Summable (fun u : ℤ × ℤ => decay u.1 * decay u.2) := s.mul_of_nonneg s p p
  have b : Summable (fun u : ℤ × ℤ × ℤ => decay u.1 * (decay u.2.1 * decay u.2.2)) :=
    s.mul_of_nonneg a p (fun u => by change 0 ≤ decay u.1 * decay u.2; exact mul_nonneg (p u.1) (p u.2))
  let f := fun k : Mode => (k 0, k 1, k 2)
  have inj : Function.Injective f := by
    intro k l h
    simp only [f, Prod.mk.injEq] at h
    funext i
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  simpa only [Function.comp_def,f] using b.comp_injective inj

def ratio (k : Mode) := factor 4 (k,0) / factor 6 (k,0)

/-- Squared H⁴ norms of the H⁶-normalized Fourier modes are summable. -/
theorem hilbertSchmidt : Summable (fun k : Mode => ratio k ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) ?_ (series.mul_left (constant^4))
  intro k
  let j : Label := (k,0)
  have c : 0 < constant := add_pos zero_lt_one (inv_pos.mpr TorusGradient.unitPos)
  have w : 0 < weight j := zero_lt_one.trans_le (oneWeight j)
  have b (i : Fin 3) : 0 < offset (k i) := offsetPos _
  have pw (i : Fin 3) := Real.rpow_le_rpow (b i).le (upper j i)
    (by norm_num : (0 : ℝ) ≤ 4/3)
  have h : offset (k 0)^(4/3 : ℝ) * (offset (k 1)^(4/3 : ℝ) *
      offset (k 2)^(4/3 : ℝ)) ≤ (constant * weight j)^4 := by
    have t := mul_le_mul (pw 0) (mul_le_mul (pw 1) (pw 2)
      (Real.rpow_nonneg (b 2).le _) (by positivity)) (by
        have := b 1; have := b 2; positivity) (by positivity)
    convert t using 1
    rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]
    norm_num
  have r : ratio k = (weight j ^ 2)⁻¹ := by
    change weight j ^ 4 / weight j ^ 6 = _
    field_simp
  rw [r]
  rw [mul_pow] at h
  have p0 := Real.rpow_pos_of_pos (b 0) (4/3)
  have p1 := Real.rpow_pos_of_pos (b 1) (4/3)
  have p2 := Real.rpow_pos_of_pos (b 2) (4/3)
  unfold decay
  field_simp
  convert h using 1 <;> ring

theorem components (α : Type*) [Fintype α] :
    Summable (fun i : Mode × α => ratio i.1 ^ 2) := by
  refine (summable_prod_of_nonneg (fun i => sq_nonneg _)).mpr
    ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
  simpa [tsum_fintype] using hilbertSchmidt.mul_left (Fintype.card α : ℝ)

/-- Use volume on the time interval for μ. Both families and their
derivatives can be placed in α. Only convergence on individual modes
and a common H⁴ bound are used before summing over all modes. -/
theorem integrated {α V : Type*} [Fintype α] [NormedAddCommGroup V]
    (μ : Measure ℝ) [IsFiniteMeasure μ] (x : ℕ → Mode × α → ℝ → V)
    (y : Mode × α → ℝ → V) (C : ℝ)
    (meas : ∀ M i, AEStronglyMeasurable (fun t => ‖x M i t - y i t‖^2) μ)
    (strong : ∀ i, ∀ᵐ t ∂μ, Tendsto (fun M => x M i t) atTop (𝓝 (y i t)))
    (bound : ∀ i, ∀ᵐ t ∂μ, ∀ M, ‖x M i t‖ ≤ C * ratio i.1) :
    Tendsto (fun M => ∑' i, ∫ t, ‖x M i t - y i t‖^2 ∂μ) atTop (𝓝 0) := by
  have dom (M : ℕ) (i : Mode × α) :
      ∀ᵐ t ∂μ, ‖‖x M i t - y i t‖^2‖ ≤ (2*C)^2 * ratio i.1^2 := by
    filter_upwards [bound i, strong i] with t h p
    have lim := le_of_tendsto p.norm (Eventually.of_forall h)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    linarith [norm_sub_le (x M i t) (y i t), h M]
  have point (i : Mode × α) :
      Tendsto (fun M => ∫ t, ‖x M i t - y i t‖^2 ∂μ) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := μ) (f := fun _ => (0 : ℝ))
      (fun _ => (2*C)^2 * ratio i.1^2) (fun M => meas M i) (integrable_const _)
      (fun M => dom M i) (by
        filter_upwards [strong i] with t ht
        simpa using (ht.sub_const (y i t)).norm.pow 2)
    simpa using h
  have h := tendsto_tsum_of_dominated_convergence
    (((components α).mul_left ((2*C)^2)).mul_left (μ.real Set.univ))
    point (Eventually.of_forall fun M i => by
      have t := norm_integral_le_of_norm_le (integrable_const _) (dom M i)
      simpa only [integral_const, smul_eq_mul] using t)
  simpa using h


open scoped ComplexInnerProductSpace

/-- Restrict the integral kernel to a finite orthonormal test family,
possibly different at every cutoff. The last hypothesis identifies the
squared kernel norm in two bases at one M, with no limit in it. -/
theorem restrictColumns {F H V α ι : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup V] [Fintype α]
    {m : ℕ → ℕ} (x y : ∀ M, Fin (m M) → F)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (p : ℕ → Mode × α → ℝ → V)
    (q : Mode × α → ℝ → V) (C : ℝ)
    (meas : ∀ M i, AEStronglyMeasurable (fun t => ‖p M i t - q i t‖^2) μ)
    (strong : ∀ i, ∀ᵐ t ∂μ, Tendsto (fun M => p M i t) atTop (𝓝 (q i t)))
    (bound : ∀ i, ∀ᵐ t ∂μ, ∀ M, ‖p M i t‖ ≤ C * ratio i.1)
    (basis : HilbertBasis ι ℂ F) (tests : ∀ M, Fin (m M) → H)
    (orth : ∀ M, Orthonormal ℂ (tests M)) (kernel : ℕ → ι → H)
    (entries : ∀ M i k, ⟪basis k, x M i - y M i⟫ = ⟪kernel M k, tests M i⟫)
    (parseval : ∀ M, HasSum (fun k => ‖kernel M k‖^2)
      (∑' i, ∫ t, ‖p M i t - q i t‖^2 ∂μ)) :
    Tendsto (fun M => ClockHilbert.energy (fun i => x M i - y M i)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (integrated μ p q C meas strong bound) (fun M => Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_
  intro M
  have h := hasSum_sum (s := Finset.univ) (fun i _ => basis.hasSum_norm_inner_sq (x M i - y M i))
  refine hasSum_le (fun k => ?_) h (parseval M)
  simp only [entries]
  convert (orth M).sum_inner_products_le (s := Finset.univ) (kernel M k) using 1
  exact Finset.sum_congr rfl fun i _ => by rw [norm_inner_symm]

end Gravity.ClockCutoff
