module
public import Gravity.SpinRows
public import Gravity.Equilibrium

/-! Proposition J.2. Means, brackets and the linearized product pulse
are separate measurements. Centered pulses here include the inverse
square root of the number of copies. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockReadout
open SpinWave SpinFourier SpinRows Set Filter Topology
open scoped ComplexInnerProductSpace

/-- At fixed cutoff, concentration fixes the normalized mean of every
Schwartz symbol. The Hilbert space may grow with the copy number. -/
theorem mean {ι : Type} [Fintype ι] {E : ℕ → Type} [∀ j, NormedAddCommGroup (E j)]
    [∀ j, InnerProductSpace ℂ (E j)] [∀ j, CompleteSpace (E j)]
    (O : ∀ j, ι → Op (E j)) (self : ∀ j i, IsSelfAdjoint (O j i))
    (ψ : ∀ j, E j) (unit : ∀ j, ‖ψ j‖ = 1) (x : ι → ℝ)
    (concentrated : Tendsto (fun j => ‖err (O j) x (ψ j)‖) atTop (𝓝 0))
    (f : Test ι) :
    Tendsto (fun j => ⟪ψ j, quantize (O j) f (ψ j)⟫) atTop (𝓝 (f (point x))) := by
  have lim := concentrated.const_mul (readCost f)
  rw [mul_zero] at lim
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [lim.eventually (gt_mem_nhds he)] with j hj
  have t := norm_inner_le_norm (𝕜 := ℂ) (ψ j)
    (quantize (O j) f (ψ j) - f (point x) • ψ j)
  rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, unit, RCLike.ofReal_one,
    one_pow, mul_one, one_mul] at t
  rw [dist_eq_norm]
  exact lt_of_le_of_lt (t.trans (readout (self j) f x (ψ j))) hj

/-- The bracket limit is supplied by the symbol calculus, independently
of the information. Neither a vanishing limit nor a displacement law is
assumed. -/
theorem weakClosure {E : ℕ → ℕ → Type} [∀ M j, NormedAddCommGroup (E M j)]
    [∀ M j, InnerProductSpace ℂ (E M j)]
    (A B : ∀ M j, E M j →ₗ[ℂ] E M j)
    (sa : ∀ M j, (A M j).IsSymmetric) (sb : ∀ M j, (B M j).IsSymmetric)
    (ψ : ∀ M j, E M j)
    (silent : ∀ ε : ℝ, 0 < ε → ∀ᶠ M in atTop, ∀ᶠ j in atTop,
      4*‖A M j (ψ M j)‖^2 < ε ∧ 4*‖B M j (ψ M j)‖^2 < ε)
    {cut : ℕ → ℂ} {bracket : ℂ}
    (phase : ∀ M, Tendsto (fun j =>
      ⟪ψ M j, A M j (B M j (ψ M j)) - B M j (A M j (ψ M j))⟫) atTop (𝓝 (cut M)))
    (limit : Tendsto cut atTop (𝓝 bracket)) : bracket = 0 := by
  by_contra ne
  have pos := norm_pos_iff.mpr ne
  have small := silent _ pos
  obtain ⟨M, hm, h⟩ := (small.and (limit.norm.eventually (lt_mem_nhds
    (half_lt_self pos)))).exists
  have upper : ‖cut M‖ ≤ ‖bracket‖/2 := by
    apply le_of_tendsto (phase M).norm
    filter_upwards [hm] with j hj
    apply (Equilibrium.clockBound _ _ (sa M j) (sb M j) (ψ M j)).trans
    nlinarith [hj.1, hj.2, sq_nonneg (‖A M j (ψ M j)‖ - ‖B M j (ψ M j)‖)]
  exact h.not_ge upper

variable {σ : Type} [Fintype σ] {N : ℕ}

def centeredRow (A : Op (Row σ)) (v : Row σ) := A - expect A v • (1 : Op (Row σ))

theorem perpendicular {A : Op (Row σ)} (self : IsSelfAdjoint A) {v : Row σ} (unit : ‖v‖ = 1) :
    ⟪v, centeredRow A v v⟫ = 0 := by
  have e : (expect A v : ℂ) = ⟪v, A v⟫ :=
    Complex.conj_eq_iff_re.mp ((inner_conj_symm _ _).trans (self.isSymmetric v v))
  change ⟪v, A v - expect A v • v⟫ = 0
  rw [inner_sub_right, ← Complex.coe_smul, inner_smul_right, e, inner_self_eq_norm_sq_to_K, unit]
  simp

def insert (q : Fin N → Row σ) (A : Op (Row σ)) (i : Fin N) :=
  site i (centeredRow A (q i)) (tensor q)

/-- Exact variance addition, including nonidentical copies. A copy can
itself be a block of entangled rows. -/
theorem product (q : Fin N → Row σ) (unit : ∀ i, ‖q i‖ = 1) (A : Op (Row σ))
    (self : IsSelfAdjoint A) :
    ‖∑ i, insert q A i‖^2 = ∑ i, ‖centeredRow A (q i) (q i)‖^2 := by
  have cross (i j : Fin N) (h : j ≠ i) : ⟪insert q A i, insert q A j⟫ = 0 := by
    rw [insert, insert, siteTensor, siteTensor, factor]
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    rw [Function.update_of_ne h, Function.update_self]
    exact perpendicular self (unit j)
  have diag (i : Fin N) : ⟪insert q A i, insert q A i⟫ =
      ⟪centeredRow A (q i) (q i), centeredRow A (q i) (q i)⟫ := by
    rw [insert, siteTensor, factor, Finset.prod_eq_single i]
    · rw [Function.update_self]
    · intro j _ ne
      rw [Function.update_of_ne ne, inner_self_eq_norm_sq_to_K, unit]
      simp
    · simp
  have r : ⟪∑ i, insert q A i, ∑ i, insert q A i⟫ =
      ∑ i, ⟪centeredRow A (q i) (q i), centeredRow A (q i) (q i)⟫ := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, Finset.sum_eq_single i, diag]
    · exact fun j _ h => cross i j h
    · simp
  simpa only [Complex.re_sum, show ∀ x : Many σ N, (⟪x,x⟫).re = ‖x‖^2 from
    fun x => inner_self_eq_norm_sq (𝕜 := ℂ) x,
    show ∀ x : Row σ, (⟪x,x⟫).re = ‖x‖^2 from
      fun x => inner_self_eq_norm_sq (𝕜 := ℂ) x] using congrArg Complex.re r

theorem linearInformation {q : Row σ} (unit : ‖q‖ = 1) (A : Op (Row σ))
    (self : IsSelfAdjoint A) {n J : ℕ} (hj : 0 < J) :
    4 * ‖∑ i : Fin (n*J), insert (fun _ => q) A i‖^2 / (J:ℝ) =
      4 * n * ‖A q - expect A q • q‖^2 := by
  rw [product _ (fun _ => unit) A self]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  change 4 * ((n:ℝ) * J * ‖A q - expect A q • q‖^2) / J = _
  field_simp

end Gravity.ClockReadout
