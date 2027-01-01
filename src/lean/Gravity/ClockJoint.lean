module
public import Gravity.ClockBudget

/-! Uniform suppression with the finite-spin approximation proved on the
nJ-row tensor space. The cutoff hypotheses concern classical gradients only. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockBoson
open ClockTruncation ClockFock ClockPackets Module Filter Topology Complex
open scoped ComplexInnerProductSpace ComplexConjugate

variable {σ : Type} [Fintype σ] [DecidableEq σ]

open Matrix Set ClockTrace ClockHilbert ClockCutoff MeasureTheory
open scoped MatrixOrder ComplexOrder

theorem select {ι P : Type} [Fintype ι] [DecidableEq ι] [TopologicalSpace P]
    [FirstCountableTopology P] (W : Device σ ι P) {m : ℕ}
    (L : Matrix (Phase σ) (Fin m) ℂ) (realL : Lᴴ = Lᵀ) {a b : ℝ}
    (hab : a ≤ b) (paths : represents W L a b) {ε : ℝ} (he : 0 < ε) :
    ∃ u : ClockPackets.Family σ, prepared W u ∧ ∀ᶠ J in atTop, ∀ t ∈ Icc a b, ∀ p ∈ W.K,
      4 * signal W u J t p ^ 2 ≤
        16 * ClockUniform.constant a b * (2*norm₁ (Lᴴ * symplectic σ * L) + ε) + 8*ε^2 := by
  obtain ⟨δ,_,s⟩ := ClockSqueeze.nearOptimal L realL (symplectic σ) skew alternating square he
  let D := ClockSqueeze.twice (ClockTrace.root L δ) (symplectic σ)
  obtain ⟨tr,hp,_,_,pure,_,trace⟩ := s
  obtain ⟨u,hu,approx⟩ := fixed W hp tr pure (max |a| |b|) he
  refine ⟨u,hu,?_⟩
  have pos : 0 ≤ ClockUniform.constant a b := by
    unfold ClockUniform.constant
    split
    · norm_num
    · have := sub_nonneg.mpr hab
      positivity
  filter_upwards [approx] with J hj t ht p h
  have small : |t| ≤ max |a| |b| := abs_le.mpr
    ⟨(neg_le.mpr ((neg_le_abs a).trans (le_max_left _ _))).trans ht.1,
      ht.2.trans ((le_abs_self b).trans (le_max_right _ _))⟩
  have clos : |signal W u J t p - width W D t p| < ε := hj t small p h
  have bd : (width W D t p)^2 ≤ 4 * ClockUniform.constant a b * (Lᴴ * D * L).trace.re :=
    budget paths hp ht h
  have e := pow_le_pow_left₀ (abs_nonneg _) clos.le 2
  rw [sq_abs] at e
  have z : 2*(Lᴴ * D * L).trace.re ≤ 2 * norm₁ (Lᴴ * symplectic σ * L) + ε := trace
  linarith only [sq_nonneg (signal W u J t p - 2*width W D t p), bd, e,
    mul_le_mul_of_nonneg_left z pos]

variable {S I P : ℕ → Type} [∀ M, Fintype (S M)] [∀ M, DecidableEq (S M)]
  [∀ M, Fintype (I M)] [∀ M, DecidableEq (I M)]
  [∀ M, TopologicalSpace (P M)] [∀ M, FirstCountableTopology (P M)]

theorem uniform (W : ∀ M, Device (S M) (I M) (P M)) {m : ℕ → ℕ}
    (L : ∀ M, Matrix (Phase (S M)) (Fin (m M)) ℂ) (realL : ∀ M, (L M)ᴴ = (L M)ᵀ)
    {a b : ℝ} (hab : a ≤ b) (paths : ∀ M, represents (W M) (L M) a b)
    (lim : Tendsto (fun M => norm₁ ((L M)ᴴ * symplectic (S M) * L M)) atTop (𝓝 0)) :
    ∃ u : ∀ M, ClockPackets.Family (S M), (∀ M, prepared (W M) (u M)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ M in atTop, ∀ᶠ J in atTop, ∀ t ∈ Icc a b, ∀ p ∈ (W M).K,
        4 * signal (W M) (u M) J t p ^ 2 < ε := by
  choose u hu h using fun M => select (W M) (L M) (realL M) hab (paths M)
    (ε := 1/((M:ℝ)+1)) (by positivity)
  refine ⟨u,hu,fun ε he => ?_⟩
  have l := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have t := (((lim.const_mul 2).add l).const_mul (16 * ClockUniform.constant a b)).add
    ((l.pow 2).const_mul 8)
  simp only [mul_zero, add_zero, show (0:ℝ)^2 = 0 by norm_num] at t
  filter_upwards [t.eventually (gt_mem_nhds he)] with M hM
  filter_upwards [h M] with J hJ t ht p hp
  exact (hJ t ht p hp).trans_lt hM

/-- The same state works for both readouts and every time. Neither a
vanishing information bound nor an embedding of the desired covariance is an input. -/
theorem suppression (W : ∀ M, Device (S M) (I M) (P M)) {m : ℕ → ℕ}
    (L : ∀ M, Matrix (Phase (S M)) (Fin (m M)) ℂ) (realL : ∀ M, (L M)ᴴ = (L M)ᵀ)
    {a b : ℝ} (hab : a ≤ b) (paths : ∀ M, represents (W M) (L M) a b)
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (B : F →ₗ[ℂ] F) (sym : B.IsSymmetric)
    (x y : ∀ M, Fin (m M) → F) (pulses : Set F)
    (paired : ∀ v ∈ pulses, ∀ w ∈ pulses, ⟪v,B w⟫ = 0)
    (assembled : ∀ M i, y M i ∈ closure (Submodule.span ℂ pulses : Set F))
    (rep : ∀ M i j, Complex.I * ((L M)ᴴ * symplectic (S M) * L M) i j = ⟪x M i,B (x M j)⟫)
    {H V α ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup V] [Fintype α]
    (μ : Measure ℝ) [IsFiniteMeasure μ] (p : ℕ → Mode × α → ℝ → V)
    (q : Mode × α → ℝ → V) (K : ℝ)
    (meas : ∀ M i, AEStronglyMeasurable (fun t => ‖p M i t - q i t‖^2) μ)
    (strong : ∀ i, ∀ᵐ t ∂μ, Tendsto (fun M => p M i t) atTop (𝓝 (q i t)))
    (growth : ∀ i, ∀ᵐ t ∂μ, ∀ M, ‖p M i t‖ ≤ K * ratio i.1)
    (basis : HilbertBasis ι ℂ F) (tests : ∀ M, Fin (m M) → H)
    (orth : ∀ M, Orthonormal ℂ (tests M)) (kernel : ℕ → ι → H)
    (entries : ∀ M i k, ⟪basis k, x M i - y M i⟫ = ⟪kernel M k, tests M i⟫)
    (parseval : ∀ M, HasSum (fun k => ‖kernel M k‖^2)
      (∑' i, ∫ t, ‖p M i t - q i t‖^2 ∂μ))
    {C : ℝ} (hc : 0 ≤ C) (bound : ∀ M, ClockHilbert.energy (fun i => B (x M i + y M i)) ≤ C) :
    ∃ u : ∀ M, ClockPackets.Family (S M), (∀ M, prepared (W M) (u M)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ M in atTop, ∀ᶠ J in atTop, ∀ t ∈ Icc a b, ∀ p ∈ (W M).K,
        4 * signal (W M) (u M) J t p ^ 2 < ε := by
  have iso := fun M i j => ClockUniform.nullSpan B sym pulses paired (assembled M i) (assembled M j)
  have hs := restrictColumns x y μ p q K meas strong growth basis tests orth kernel entries parseval
  have t := traceLimit B sym x y iso (fun M => Complex.I • ((L M)ᴴ * symplectic (S M) * L M))
    rep hs hc bound
  simp only [ClockTrace.phase] at t
  exact uniform W L realL hab paths t

end Gravity.ClockBoson
