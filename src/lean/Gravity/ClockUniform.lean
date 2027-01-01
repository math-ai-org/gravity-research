module
public import Gravity.ClockTime
public import Gravity.ClockCutoff

/-! Appendix J.4. The finite-spin approximation is separated from the
choice of covariance. Its error need only tend to zero at fixed cutoff.
The test type U can be the unit ball of the direct sum of the two test spaces. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockUniform

open Set Filter Topology Matrix ClockTime ClockHilbert MeasureTheory ClockCutoff
open scoped ComplexInnerProductSpace ComplexOrder

variable {U E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def cost (a b : ℝ) (q dq : ℝ → E) :=
  if a = b then ‖q a‖^2 else ∫ r in a..b, mass q dq r

def constant (a b : ℝ) := if a = b then 1 else 2 + 1/(b-a)

theorem control {a b : ℝ} (q dq : ℝ → E)
    (d : ∀ t ∈ Icc a b, HasDerivAt q (dq t) t) (c : ContinuousOn dq (Icc a b))
    {t : ℝ} (ht : t ∈ Icc a b) : ‖q t‖^2 ≤ constant a b * cost a b q dq := by
  by_cases h : a = b
  · subst b
    have e : t = a := le_antisymm ht.2 ht.1
    simp [constant, cost, e]
  · simpa [constant, cost, h] using sobolev (lt_of_le_of_ne (ht.1.trans ht.2) h) q dq d c ht

/-- The output has the order of quantifiers of (J.9). One and the same
approximation must work for all t and u at fixed M and J. -/
theorem iterated {a b : ℝ} (hab : a ≤ b) (q dq : ℕ → U → ℝ → E)
    (d : ∀ M u t, t ∈ Icc a b → HasDerivAt (q M u) (dq M u t) t)
    (c : ∀ M u, ContinuousOn (dq M u) (Icc a b))
    {A : ℕ → ℝ} (ha : Tendsto A atTop (𝓝 0))
    (budget : ∀ M u, cost a b (q M u) (dq M u) ≤ A M)
    (size : ℕ → ℕ → ℝ → U → ℝ) (err : ℕ → ℕ → ℝ)
    (small : ∀ M, Tendsto (err M) atTop (𝓝 0))
    (approx : ∀ M, ∀ᶠ J in atTop, ∀ t ∈ Icc a b, ∀ u,
      |size M J t u - ‖q M u t‖| ≤ err M J) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ M in atTop, ∀ᶠ J in atTop, ∀ t ∈ Icc a b, ∀ u,
      4 * (size M J t u)^2 < ε := by
  have pos : 0 ≤ constant a b := by
    unfold constant
    split
    · norm_num
    · have := sub_nonneg.mpr hab
      positivity
  intro ε he
  have cut : Tendsto (fun M => 8 * (constant a b * A M)) atTop (𝓝 0) := by
    simpa using (ha.const_mul (constant a b)).const_mul 8
  filter_upwards [cut.eventually (gt_mem_nhds (half_pos he))] with M hM
  have row : Tendsto (fun j => 8 * (err M j)^2) atTop (𝓝 0) := by
    simpa using ((small M).pow 2).const_mul 8
  filter_upwards [row.eventually (gt_mem_nhds (half_pos he)), approx M] with J hJ h
  intro t ht u
  have z := (control _ _ (d M u) (c M u) ht).trans
    (mul_le_mul_of_nonneg_left (budget M u) pos)
  have rem := pow_le_pow_left₀ (abs_nonneg _) (h t ht u) 2
  rw [sq_abs] at rem
  nlinarith [sq_nonneg (size M J t u - 2*‖q M u t‖)]

/-- Finite-spin data required for each pure covariance. Q and dQ are
the quadrature vector and its time derivative after truncation. The trace
budget includes the truncation error. No information limit is required. -/
def approximates {State : ℕ → Type*} (a b : ℝ) (A : ℝ)
    (size : ∀ J, State J → ℝ → U → ℝ) (ψ : ∀ J, State J)
    (Q dQ : U → ℝ → E) (err : ℕ → ℝ) :=
  (∀ u t, t ∈ Icc a b → HasDerivAt (Q u) (dQ u t) t) ∧
  (∀ u, ContinuousOn (dQ u) (Icc a b)) ∧
  (∀ u, cost a b (Q u) (dQ u) ≤ A) ∧ Tendsto err atTop (𝓝 0) ∧
  ∀ᶠ J in atTop, ∀ t ∈ Icc a b, ∀ u, |size J (ψ J) t u - ‖Q u t‖| ≤ err J

/-- Pairing passes to the closed span of the continuum pulses. The
limiting columns may use arbitrary linear combinations of times and
test directions. No orthogonality of the cutoff columns is assumed. -/
theorem nullSpan {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (S : F →ₗ[ℂ] F) (sym : S.IsSymmetric) (pulses : Set F)
    (pair : ∀ v ∈ pulses, ∀ w ∈ pulses, ⟪v, S w⟫ = 0)
    {v w : F} (hv : v ∈ closure (Submodule.span ℂ pulses : Set F))
    (hw : w ∈ closure (Submodule.span ℂ pulses : Set F)) : ⟪v, S w⟫ = 0 := by
  have ext (z : F) (h : ∀ p ∈ pulses, ⟪p, z⟫ = 0) :
      closure (Submodule.span ℂ pulses : Set F) ⊆ {u | ⟪u,z⟫ = 0} := by
    apply closure_minimal _ (isClosed_eq (continuous_id.inner continuous_const) continuous_const)
    intro u hu
    change ⟪u,z⟫ = 0
    change u ∈ Submodule.span ℂ pulses at hu
    induction hu using Submodule.span_induction with
    | mem p hp => exact h p hp
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, zero_add]
    | smul a x _ hx => rw [inner_smul_left, hx, mul_zero]
  apply ext (S w) _ hv
  intro p hp
  have t : ⟪w, S p⟫ = 0 := ext (S p) (fun q hq => pair q hq p hp) hw
  rw [← sym, ← inner_conj_symm, t, map_zero]

/-- Conditional reduction from convergence on Fourier modes and a
finite-cutoff realization for arbitrary pure covariances. The finite-spin
input is uniform in tests and time, with no rate required in M. -/
theorem suppression {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {m n : ℕ → ℕ} (S : F →ₗ[ℂ] F) (sym : S.IsSymmetric)
    (x y : ∀ M, Fin (m M) → F)
    (pulses : Set F) (paired : ∀ v ∈ pulses, ∀ w ∈ pulses, ⟪v, S w⟫ = 0)
    (assembled : ∀ M i, y M i ∈ closure (Submodule.span ℂ pulses : Set F))
    (L : ∀ M, Matrix (Fin (n M)) (Fin (m M)) ℂ) (realL : ∀ M, (L M)ᴴ = (L M)ᵀ)
    (J : ∀ M, Matrix (Fin (n M)) (Fin (n M)) ℂ)
    (hj : ∀ M, (J M)ᴴ = -J M) (tr : ∀ M, (J M)ᵀ = -J M)
    (jj : ∀ M, J M * J M = -1)
    (rep : ∀ M i j, Complex.I * ((L M)ᴴ * J M * L M) i j = ⟪x M i, S (x M j)⟫)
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
    {C : ℝ} (hc : 0 ≤ C) (bound : ∀ M, energy (fun i => S (x M i + y M i)) ≤ C)
    {a b : ℝ} (hab : a ≤ b) {State : ℕ → ℕ → Type*}
    (size : ∀ M j, State M j → ℝ → U → ℝ)
    (embed : ∀ M (D : Matrix (Fin (n M)) (Fin (n M)) ℂ),
      Dᵀ = D → D.PosSemidef → (D + Complex.I • J M).PosSemidef →
      (D - Complex.I • J M).PosSemidef → D * J M * D = J M →
      ∃ ψ, ∃ Q dQ : U → ℝ → E, ∃ err,
        approximates a b (2*((L M)ᴴ * D * L M).trace.re + 1 / ((M : ℝ)+1))
          (size M) ψ Q dQ err) :
    ∃ ψ : ∀ M j, State M j, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ M in atTop, ∀ᶠ j in atTop, ∀ t ∈ Icc a b, ∀ u,
        4 * (size M j (ψ M j) t u)^2 < ε := by
  have iso := fun M i j => nullSpan S sym pulses paired (assembled M i) (assembled M j)
  have hs := restrictColumns x y μ p q K meas strong growth basis tests orth kernel entries parseval
  obtain ⟨D, dist, lim⟩ := jointLimit S sym x y iso L realL J hj tr jj rep hs hc bound
  choose ψ Q dQ err spec using fun M => embed M (D M) (dist M).1 (dist M).2.1
    (dist M).2.2.1 (dist M).2.2.2.1 (dist M).2.2.2.2
  have h := lim.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [add_zero] at h
  exact ⟨ψ, iterated hab Q dQ (fun M => (spec M).1) (fun M => (spec M).2.1)
    h (fun M => (spec M).2.2.1) (fun M j => size M j (ψ M j)) err
    (fun M => (spec M).2.2.2.1) (fun M => (spec M).2.2.2.2)⟩

end Gravity.ClockUniform
