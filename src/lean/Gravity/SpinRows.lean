module
public import Gravity.SpinDynamics

/-! Tensor powers in coordinates. A site operator acts on one fibre of
the array of amplitudes. Summing fibre norms controls the operator norm
even on entangled states. -/
noncomputable section
@[expose] public section
namespace Gravity.SpinRows
open SpinWave Function Finset
open scoped ComplexInnerProductSpace

abbrev Row (σ : Type) := EuclideanSpace ℂ σ
abbrev Many (σ : Type) (N : ℕ) := Row (Fin N → σ)
variable {σ ι : Type} [Fintype σ] {N : ℕ}

def tensor (q : Fin N → Row σ) : Many σ N :=
  WithLp.toLp 2 fun w => ∏ j, q j (w j)

def power (q : Row σ) (N : ℕ) := tensor (fun _ : Fin N => q)

theorem factor (q r : Fin N → Row σ) :
    ⟪tensor q, tensor r⟫ = ∏ j, ⟪q j, r j⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, tensor,
    map_prod, Fintype.prod_sum, ← prod_mul_distrib]

theorem normalized {q : Row σ} (hq : ‖q‖ = 1) (N : ℕ) : ‖power q N‖ = 1 := by
  have h := factor (fun _ : Fin N => q) (fun _ => q)
  rw [inner_self_eq_norm_sq_to_K] at h
  have e := congrArg Complex.re h
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  simpa [power, inner_self_eq_norm_sq_to_K, hq, sq, ← Complex.ofReal_mul] using e

def slice (j : Fin N) (v : Many σ N) (w : Fin N → σ) : Row σ :=
  WithLp.toLp 2 fun b => v (update w j b)

def site (j : Fin N) (A : Op (Row σ)) : Op (Many σ N) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v => WithLp.toLp 2 fun w => A (slice j v w) (w j)
    map_add' := by
      intro x y
      refine PiLp.ext fun w => ?_
      change A (slice j (x+y) w) (w j) = _
      rw [show slice j (x+y) w = slice j x w + slice j y w from rfl, map_add]; rfl
    map_smul' := by
      intro c x
      refine PiLp.ext fun w => ?_
      change A (slice j (c • x) w) (w j) = _
      rw [show slice j (c • x) w = c • slice j x w from rfl, map_smul]; rfl }

theorem onSlice (j : Fin N) (A : Op (Row σ)) (v : Many σ N) (w : Fin N → σ) :
    slice j (site j A v) w = A (slice j v w) := by
  refine PiLp.ext fun b => ?_
  change A (slice j v (update w j b)) (update w j b j) = _
  simp [slice]

omit [Fintype σ] in
def swap (j : Fin N) : ((Fin N → σ) × σ) ≃ ((Fin N → σ) × σ) :=
  let g := fun z : (Fin N → σ) × σ => (update z.1 j z.2, z.1 j)
  have h : LeftInverse g g := by intro z; simp [g]
  ⟨g, g, h, h⟩

theorem count {R : Type} [AddCommMonoid R] (j : Fin N) (f : (Fin N → σ) → R) :
    ∑ w : Fin N → σ, ∑ b : σ, f (update w j b) = Fintype.card σ • ∑ w, f w := by
  have e := (swap (σ := σ) j).sum_comp (fun z => f z.1)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at e
  refine e.trans ?_
  simp [sum_nsmul]

theorem normSlice (j : Fin N) (v : Many σ N) :
    ∑ w, ‖slice j v w‖^2 = (Fintype.card σ : ℝ) * ‖v‖^2 := by
  simp only [EuclideanSpace.norm_sq_eq, slice]
  exact (count j (fun w => ‖v w‖^2)).trans (nsmul_eq_mul _ _)

theorem innerSlice (j : Fin N) (v u : Many σ N) :
    ∑ w, ⟪slice j v w, slice j u w⟫ = (Fintype.card σ : ℂ) * ⟪v, u⟫ := by
  simp only [PiLp.inner_apply, slice]
  exact (count j (fun w => ⟪v w,u w⟫)).trans (nsmul_eq_mul _ _)

theorem siteNorm [Nonempty σ] (j : Fin N) (A : Op (Row σ)) :
    ‖site j A‖ ≤ ‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < Fintype.card σ by positivity)
  rw [← normSlice j, mul_pow, mul_left_comm, ← normSlice j, Finset.mul_sum]
  exact sum_le_sum fun w _ => by
    rw [onSlice, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm _) _

theorem siteHermitian [Nonempty σ] (j : Fin N) {A : Op (Row σ)} (ha : IsSelfAdjoint A) :
    IsSelfAdjoint (site j A) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro v u
  change ⟪site j A v, u⟫ = ⟪v, site j A u⟫
  apply mul_left_cancel₀ (show (Fintype.card σ : ℂ) ≠ 0 by exact_mod_cast Fintype.card_ne_zero)
  rw [← innerSlice j, ← innerSlice j]
  exact sum_congr rfl fun w _ => by rw [onSlice, onSlice]; exact ha.isSymmetric _ _

theorem siteTensor (j : Fin N) (A : Op (Row σ)) (q : Fin N → Row σ) :
    site j A (tensor q) = tensor (update q j (A (q j))) := by
  refine PiLp.ext fun w => ?_
  let z := ∏ i ∈ univ.erase j, q i (w i)
  have h : slice j (tensor q) w = z • q j := by
    refine PiLp.ext fun b => ?_
    change ∏ i, q i (update w j b i) = z * q j b
    rw [← prod_erase_mul _ _ (mem_univ j), update_self]
    exact congrArg (· * q j b) (prod_congr rfl fun i hi => by rw [update_of_ne (mem_erase.mp hi).1])
  change A (slice j (tensor q) w) (w j) = ∏ i, update q j (A (q j)) i (w i)
  rw [h, map_smul, ← prod_erase_mul _ _ (mem_univ j), update_self]
  change z * A (q j) (w j) = _
  exact congrArg (· * A (q j) (w j)) (prod_congr rfl fun i hi => by
    rw [update_of_ne (mem_erase.mp hi).1])

theorem tensorExt {A B : Op (Many σ N)} (h : ∀ q, A (tensor q) = B (tensor q)) : A = B := by
  classical
  let e := EuclideanSpace.basisFun (Fin N → σ) ℂ
  have basis (w : Fin N → σ) :
      e w = tensor (fun j => EuclideanSpace.single (w j) 1) := by
    refine PiLp.ext fun u => ?_
    simp [e, EuclideanSpace.basisFun_apply, EuclideanSpace.single, PiLp.single_apply,
      tensor, prod_boole, funext_iff]
  apply ContinuousLinearMap.ext
  intro v
  rw [← e.sum_repr v, map_sum, map_sum]
  exact sum_congr rfl fun w _ => by rw [map_smul, map_smul, basis, h]

theorem disjoint {j k : Fin N} (h : j ≠ k) (A B : Op (Row σ)) :
    site j A * site k B = site k B * site j A := by
  apply tensorExt
  intro q
  change site j A (site k B (tensor q)) = site k B (site j A (tensor q))
  simp only [siteTensor, update_of_ne h, update_of_ne h.symm, update_comm h]

def liftSite (j : Fin N) : Op (Row σ) →ₗ[ℂ] Op (Many σ N) where
  toFun := site j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem siteMul (j : Fin N) (A B : Op (Row σ)) :
    site j (A * B) = site j A * site j B := by
  apply ContinuousLinearMap.ext
  intro v
  refine PiLp.ext fun w => ?_
  change A (B (slice j v w)) (w j) = A (slice j (site j B v) w) (w j)
  rw [onSlice]

def average (o : ι → Op (Row σ)) (N : ℕ) (a : ι) : Op (Many σ N) :=
  (N : ℝ)⁻¹ • ∑ j : Fin N, site j (o a)

theorem hermitian [Nonempty σ] {o : ι → Op (Row σ)} (ho : ∀ a, IsSelfAdjoint (o a))
    (N : ℕ) (a : ι) : IsSelfAdjoint (average o N a) := by
  unfold IsSelfAdjoint average
  rw [star_smul, star_trivial, star_sum]
  exact congrArg ((N : ℝ)⁻¹ • ·) (sum_congr rfl fun j _ => siteHermitian j (ho a))

theorem uniform [Nonempty σ] (o : ι → Op (Row σ)) (hn : 0 < N) (a : ι) :
    ‖average o N a‖ ≤ ‖o a‖ := by
  rw [average, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hp : 0 < (N : ℝ) := by exact_mod_cast hn
  apply (inv_mul_le_iff₀ hp).mpr
  exact (norm_sum_le _ _).trans ((sum_le_sum (fun j _ => siteNorm j (o a))).trans_eq (by simp))

variable [Fintype ι]

def scaled (n : ℕ) (c : ι → ι → ι → ℝ) (p a b : ι) := (n : ℝ)⁻¹ * c p a b

theorem sameSite {o : ι → Op (Row σ)} {c : ι → ι → ι → ℝ}
    (law : LieLaw o 1 c) (j : Fin N) (p a : ι) :
    (Complex.I • site j (o p)) * site j (o a) - site j (o a) * (Complex.I • site j (o p)) =
      ∑ b, c p a b • site j (o b) := by
  have h := law p a
  rw [one_smul] at h
  have e := congrArg (liftSite (σ := σ) j) h
  rw [map_sub, map_sum] at e
  have realMap (r : ℝ) (A : Op (Row σ)) : liftSite j (r • A) = r • liftSite j A :=
    map_smul ((liftSite j).restrictScalars ℝ) _ _
  simp only [realMap] at e
  change site j _ - site j _ = _ at e
  rw [siteMul, siteMul] at e
  exact e

theorem averageLaw {o : ι → Op (Row σ)} {c : ι → ι → ι → ℝ}
    (law : LieLaw o 1 c) {n J : ℕ} (hn : 0 < n) (hj : 0 < J) :
    LieLaw (average o (n*J)) J (scaled n c) := by
  let N := n*J
  have diag (j : Fin N) (p a : ι) :
      ∑ k : Fin N, ((Complex.I • site j (o p)) * site k (o a) -
        site k (o a) * (Complex.I • site j (o p))) = ∑ b, c p a b • site j (o b) := by
    rw [sum_eq_single j, sameSite law]
    · intro k _ h
      rw [smul_mul_assoc, mul_smul_comm, disjoint h.symm, sub_self]
    · simp
  intro p a
  let R := (N : ℝ)⁻¹
  change (J : ℝ) • ((Complex.I • R • ∑ j : Fin N, site j (o p)) *
    (R • ∑ k : Fin N, site k (o a)) - (R • ∑ k : Fin N, site k (o a)) *
    (Complex.I • R • ∑ j : Fin N, site j (o p))) =
    ∑ b, ((n : ℝ)⁻¹ * c p a b) • R • ∑ j : Fin N, site j (o b)
  rw [smul_comm Complex.I R]
  simp only [smul_mul_assoc R, mul_smul_comm R, ← smul_sub]
  rw [smul_sum, Finset.sum_mul, Finset.mul_sum, ← sum_sub_distrib]
  have eq : (J : ℝ) * (R * R) = (n : ℝ)⁻¹ * R := by
    simp only [R, N, Nat.cast_mul]
    field_simp
  simp only [Finset.sum_mul, Finset.mul_sum, ← sum_sub_distrib, diag, smul_smul, eq]
  rw [sum_comm]
  simp only [smul_sum, smul_smul, mul_assoc, mul_comm]

def expect (A : Op (Row σ)) (q : Row σ) := ⟪q, A q⟫.re

omit [Fintype ι] in
theorem expectBound {q : Row σ} (hq : ‖q‖ = 1) (A : Op (Row σ)) :
    |expect A q| ≤ ‖A‖ := by
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  rw [hq, one_mul]
  simpa [hq] using A.le_opNorm q

def fluctuations (A : Op (Row σ)) (q : Row σ) (j : Fin N) :=
  site j A (power q N) - expect A q • power q N

omit [Fintype ι] in
theorem orthogonal {q : Row σ} (hq : ‖q‖ = 1) {A : Op (Row σ)} (ha : IsSelfAdjoint A)
    {j k : Fin N} (h : j ≠ k) :
    ⟪fluctuations A q j, fluctuations A q k⟫ = 0 := by
  let B := A - expect A q • (1 : Op (Row σ))
  have e : (expect A q : ℂ) = ⟪q, A q⟫ :=
    Complex.conj_eq_iff_re.mp ((inner_conj_symm _ _).trans (ha.isSymmetric q q))
  have z : ⟪q, B q⟫ = 0 := by
    change ⟪q, A q - expect A q • q⟫ = 0
    rw [inner_sub_right, ← Complex.coe_smul, inner_smul_right, e, inner_self_eq_norm_sq_to_K, hq]
    simp
  have eq (i : Fin N) : fluctuations A q i = site i B (power q N) := by
    have id : site (σ := σ) i 1 = 1 := by
      apply ContinuousLinearMap.ext
      intro v
      refine PiLp.ext fun w => ?_
      change v (update w i (w i)) = v w
      rw [update_eq_self]
    have hB : site i B = site i A - expect A q • site i (1 : Op (Row σ)) := rfl
    rw [hB, id]
    rfl
  rw [eq, eq, power, siteTensor, siteTensor, factor]
  refine prod_eq_zero (mem_univ k) ?_
  rw [update_of_ne h.symm, update_self]
  exact z

attribute [local instance] InnerProductSpace.rclikeToReal

theorem initial [Nonempty σ] {o : ι → Op (Row σ)} {q : Row σ} {L : ℝ}
    (hn : 0 < N) (ho : ∀ a, IsSelfAdjoint (o a)) (hq : ‖q‖ = 1)
    (hl : 0 ≤ L) (op : ∀ a, ‖o a‖ ≤ L) :
    ‖err (average o N) (fun a => expect (o a) q) (power q N)‖ ≤ 2 * L / Real.sqrt N := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro a
  have hp : (N : ℝ) ≠ 0 := by positivity
  have eq : err (average o N) (fun b => expect (o b) q) (power q N) a =
      (N : ℝ)⁻¹ • ∑ j : Fin N, fluctuations (o a) q j := by
    simp only [err, average, fluctuations, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ hp]
    change (N : ℝ)⁻¹ • (∑ j : Fin N, site j (o a)) (power q N) - _ = _
    rw [evalSum]
  rw [eq]
  apply SpinLimit.initial hn _ _ (by positivity)
  · intro j k h
    rw [real_inner_eq_re_inner ℂ, orthogonal hq (ho a) h]
    simp
  intro j
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, normalized hq, mul_one, two_mul]
  exact add_le_add (by simpa [normalized hq] using
    (site j (o a)).le_of_opNorm_le ((siteNorm j (o a)).trans (op a)) (power q N))
    ((expectBound hq _).trans (op a))

end Gravity.SpinRows
