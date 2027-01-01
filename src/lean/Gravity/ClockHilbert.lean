module
public import Gravity.ClockSqueeze
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.Normed.Group.Tannery

/-! Trace control with a growing number of test directions. The two
families of columns live in a common Hilbert space. Only the limiting
columns must be mutually isotropic. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockHilbert
open Matrix Filter Topology ClockTrace
open scoped ComplexInnerProductSpace ComplexOrder MatrixOrder

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [Fintype ι] [DecidableEq ι]

theorem square (v : E) : (⟪v,v⟫).re = ‖v‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) v

theorem tangents (v : ι → E) {B : Matrix ι ι ℂ}
    (bracket : ∀ i j, Complex.I * B i j = ⟪v i, v j⟫ - ⟪v j, v i⟫) :
    2 * norm₁ B ≤ ∑ i, 4 * ‖v i‖^2 := by
  have h := information (B := B) (posSemidef_gram ℂ v) (Matrix.ext bracket)
  simpa only [gram_apply, square] using h

def energy (v : ι → E) := ∑ i, ‖v i‖^2

omit [DecidableEq ι] in
theorem traceGram (v : ι → E) : (gram ℂ v).trace.re = energy v := by
  simp only [diag_apply, gram_apply, trace, energy, Complex.re_sum, square]

omit [Fintype ι] [DecidableEq ι] in
/-- Let S = iJ. Polarization cancels the two mixed terms, even when
the cutoff and continuum columns span different subspaces. -/
theorem polarize (S : E →ₗ[ℂ] E) (sym : S.IsSymmetric) (x y : ι → E)
    (iso : ∀ i j, ⟪y i, S (y j)⟫ = 0) (B : Matrix ι ι ℂ)
    (rep : ∀ i j, B i j = ⟪x i, S (x j)⟫) (r : ℝ) :
    let d := fun i => x i - y i
    let w := fun i => S (x i + y i)
    gram ℂ (fun i => d i + (r : ℂ) • w i) =
      (gram ℂ d + (r^2 : ℝ) • gram ℂ w) + (2*r : ℝ) • B := by
  intro d w
  apply Matrix.ext
  intro i j
  simp only [gram_apply, Matrix.add_apply, Matrix.smul_apply, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, Complex.conj_ofReal, Complex.real_smul, rep]
  push_cast
  simp only [d, w, inner_sub_left, inner_sub_right, sym _ _, map_add, inner_add_left,
    inner_add_right, iso]
  ring

omit [Fintype ι] [DecidableEq ι] in
theorem pairingHermitian (S : E →ₗ[ℂ] E) (sym : S.IsSymmetric) (x : ι → E)
    {B : Matrix ι ι ℂ} (rep : ∀ i j, B i j = ⟪x i, S (x j)⟫) : B.IsHermitian := by
  apply Matrix.ext
  intro i j
  rw [conjTranspose_apply, rep, rep, Complex.star_def, inner_conj_symm, sym]

/-- No factor depending on the dimension occurs in this estimate. -/
theorem traceError (S : E →ₗ[ℂ] E) (sym : S.IsSymmetric) (x y : ι → E)
    (iso : ∀ i j, ⟪y i, S (y j)⟫ = 0) (B : Matrix ι ι ℂ)
    (rep : ∀ i j, B i j = ⟪x i, S (x j)⟫) {r : ℝ} (hr : 0 < r) :
    2*r*norm₁ B ≤ energy (fun i => x i - y i) + r^2 * energy (fun i => S (x i + y i)) := by
  let d := fun i => x i - y i
  let w := fun i => S (x i + y i)
  let P := gram ℂ d + (r^2 : ℝ) • gram ℂ w
  have pos (a : ℝ) :
      (gram ℂ d + (a^2 : ℝ) • gram ℂ w + (2*a : ℝ) • B).PosSemidef := by
    rw [← polarize S sym x y iso B rep a]
    exact posSemidef_gram _ _
  have neg : (P - (2*r : ℝ) • B).PosSemidef := by
    simpa [P, neg_sq, sub_eq_add_neg] using pos (-r)
  have h : ((2*r : ℝ) • B).IsHermitian := by
    unfold IsHermitian
    rw [conjTranspose_smul, star_trivial, (pairingHermitian S sym x rep).eq]
  have t := dominated h (pos r) neg
  rw [norm₁, CFC.abs_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2*r), trace_smul,
    trace_add, trace_smul, Complex.add_re, Complex.smul_re, Complex.smul_re, traceGram,
    traceGram] at t
  exact t

omit [InnerProductSpace ℂ E] in
/-- Strong convergence on a fixed basis with a common summable
squared-norm majorant implies Hilbert-Schmidt convergence. -/
theorem dominatedColumns {α : Type*} (x : ℕ → α → E) (y : α → E)
    (point : ∀ i, Tendsto (fun M => x M i) atTop (𝓝 (y i)))
    {mass : α → ℝ} (total : Summable mass)
    (bound : ∀ M i, ‖x M i‖^2 ≤ mass i) :
    Tendsto (fun M => ∑' i, ‖x M i - y i‖^2) atTop (𝓝 0) := by
  have byLim (i : α) : ‖y i‖^2 ≤ mass i :=
    le_of_tendsto ((point i).norm.pow 2) (Eventually.of_forall fun M => bound M i)
  have zero : (0 : ℝ) = ∑' _i : α, (0 : ℝ) := by simp
  rw [zero]
  refine tendsto_tsum_of_dominated_convergence (total.mul_left 4) (fun i => ?_)
    (Eventually.of_forall fun M i => ?_)
  · simpa using ((point i).sub_const (y i)).norm.pow 2
  · rw [Real.norm_of_nonneg (sq_nonneg _)]
    have t := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (x M i) (y i)) 2
    nlinarith [bound M i, byLim i, sq_nonneg (‖x M i‖ - ‖y i‖)]


theorem nonneg (B : Matrix ι ι ℂ) : 0 ≤ norm₁ B :=
  (Complex.nonneg_iff.mp (nonneg_iff_posSemidef.mp (CFC.abs_nonneg B)).trace_nonneg).1

/-- Convergence is in trace norm. Both the dimension and the basis of
each finite test subspace may depend on M. -/
theorem traceLimit {m : ℕ → ℕ} (S : E →ₗ[ℂ] E) (sym : S.IsSymmetric)
    (x y : ∀ M, Fin (m M) → E)
    (iso : ∀ M i j, ⟪y M i, S (y M j)⟫ = 0)
    (B : ∀ M, Matrix (Fin (m M)) (Fin (m M)) ℂ)
    (rep : ∀ M i j, B M i j = ⟪x M i, S (x M j)⟫)
    (hs : Tendsto (fun M => energy (fun i => x M i - y M i)) atTop (𝓝 0))
    {C : ℝ} (hc : 0 ≤ C) (bound : ∀ M, energy (fun i => S (x M i + y M i)) ≤ C) :
    Tendsto (fun M => norm₁ (B M)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let r := ε / (C+1)
  have hr : 0 < r := by unfold r; positivity
  have eq : r * (C+1) = ε := div_mul_cancel₀ _ (by positivity)
  filter_upwards [hs.eventually (gt_mem_nhds (mul_pos hr he))] with M h
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (nonneg _)]
  have est := traceError S sym (x M) (y M) (iso M) (B M) (rep M) hr
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 2*r)
  apply lt_of_le_of_lt est
  have b := mul_le_mul_of_nonneg_left (bound M) (sq_nonneg r)
  linarith [congrArg (r * ·) eq, sq_pos_of_pos hr]

/-- One covariance at each cutoff for the entire joint gradient matrix.
The Hilbert space hypothesis concerns the approximation of the pulled-back
columns. It does not bound their information in the chosen covariance. -/
theorem jointLimit {m n : ℕ → ℕ} (S : E →ₗ[ℂ] E) (sym : S.IsSymmetric)
    (x y : ∀ M, Fin (m M) → E)
    (iso : ∀ M i j, ⟪y M i, S (y M j)⟫ = 0)
    (L : ∀ M, Matrix (Fin (n M)) (Fin (m M)) ℂ) (realL : ∀ M, (L M)ᴴ = (L M)ᵀ)
    (J : ∀ M, Matrix (Fin (n M)) (Fin (n M)) ℂ)
    (hj : ∀ M, (J M)ᴴ = -J M) (tr : ∀ M, (J M)ᵀ = -J M)
    (jj : ∀ M, J M * J M = -1)
    (rep : ∀ M i j, Complex.I * ((L M)ᴴ * J M * L M) i j = ⟪x M i, S (x M j)⟫)
    (hs : Tendsto (fun M => energy (fun i => x M i - y M i)) atTop (𝓝 0))
    {C : ℝ} (hc : 0 ≤ C) (bound : ∀ M, energy (fun i => S (x M i + y M i)) ≤ C) :
    ∃ D : ∀ M, Matrix (Fin (n M)) (Fin (n M)) ℂ,
      (∀ M, (D M)ᵀ = D M ∧ (D M).PosSemidef ∧
        (D M + Complex.I • J M).PosSemidef ∧ (D M - Complex.I • J M).PosSemidef ∧
        D M * J M * D M = J M) ∧
      Tendsto (fun M => 2*((L M)ᴴ * D M * L M).trace.re) atTop (𝓝 0) := by
  have lim := traceLimit S sym x y iso (fun M => Complex.I • ((L M)ᴴ * J M * L M))
    rep hs hc bound
  simp only [phase] at lim
  choose δ spec using fun M => ClockSqueeze.nearOptimal (L M) (realL M) (J M)
    (hj M) (tr M) (jj M) (ε := 1 / ((M : ℝ) + 1)) (by positivity)
  refine ⟨fun M => ClockSqueeze.twice (root (L M) (δ M)) (J M), ?_, ?_⟩
  · intro M
    obtain ⟨_, a,b,c,d,e,_⟩ := spec M
    exact ⟨a,b,c,d,e⟩
  · have base := lim.const_mul 2
    have hi := base.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simp only [mul_zero, add_zero] at base hi
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le base hi
      (fun M => (spec M).2.2.2.2.2.2.1) (fun M => (spec M).2.2.2.2.2.2.2)

end Gravity.ClockHilbert
