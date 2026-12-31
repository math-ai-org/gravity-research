module
public import Gravity.SpinRealization

/-! The undeformed chart T₀ of §3.2. The real and imaginary components
of each mode are the position and momentum. A separate reference basis
vector supplies the missing probability. -/
noncomputable section
@[expose] public section
namespace Gravity.SpinStandard
open SpinChart SpinWave SpinFourier SpinRows SpinRealization Complex Set Filter
open scoped ComplexInnerProductSpace ContDiff Topology
variable {κ : Type} [Fintype κ]

def pad : Row κ →L[ℝ] Row (Option κ) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => WithLp.toLp 2 (fun i => i.elim 0 fun j => x j)
    map_add' := by intro x y; refine PiLp.ext fun i => ?_; cases i <;> simp
    map_smul' := by intro c x; refine PiLp.ext fun i => ?_; cases i <;> simp }

def dropRef : Row (Option κ) →L[ℝ] Row κ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => WithLp.toLp 2 fun i => x (some i)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

def base (κ : Type) : Row (Option κ) :=
  WithLp.toLp 2 fun i => i.elim 1 fun _ => 0

theorem normBase : ‖base κ‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  simp [EuclideanSpace.norm_sq_eq, Fintype.sum_option, base]

theorem orthogonal (x : Row κ) : ⟪base κ,pad x⟫ = 0 := by
  change ⟪base κ, WithLp.toLp 2 (fun i : Option κ => i.elim (0:ℂ) fun j => x j)⟫ = 0
  simp [PiLp.inner_apply, Fintype.sum_option, base]

theorem pair (x : Row κ) (y : Row (Option κ)) : ⟪pad x,y⟫ = ⟪x,dropRef y⟫ := by
  rw [PiLp.inner_apply, Fintype.sum_option, PiLp.inner_apply]
  change inner ℂ 0 (y none) + (∑ i, inner ℂ (x i) (y (some i))) = _
  rw [inner_zero_left, zero_add]
  rfl

theorem isometry (x : Row κ) : ‖pad x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_option, EuclideanSpace.norm_sq_eq]
  change ‖(0 : ℂ)‖^2 + _ = _
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
  rfl

def scale (n : ℕ) := Real.sqrt ((n : ℝ)⁻¹ / 2)

theorem positive {n : ℕ} (hn : 0 < n) : 0 < scale n := by
  unfold scale
  positivity

def chart {n : ℕ} (hn : 0 < n) : Chart (Row κ) (Option κ) n where
  e := base κ
  unit := normBase
  form x y := ⟪x,y⟫.im
  T := scale n • pad
  R := (scale n)⁻¹ • dropRef
  retract x := by
    change (scale n)⁻¹ • dropRef (scale n • pad x) = x
    rw [map_smul, inv_smul_smul₀ (positive hn).ne']
    rfl
  pairing x y := by
    change 2 * ⟪scale n • pad x, y⟫.im =
      (n : ℝ)⁻¹ * ⟪x, (scale n)⁻¹ • dropRef y⟫.im
    rw [← Complex.coe_smul, inner_smul_left, pair, ← Complex.coe_smul, inner_smul_right,
      Complex.conj_ofReal]
    have h : (n : ℝ)⁻¹ = 2 * (scale n)^2 := by
      rw [scale, Real.sq_sqrt (by positivity)]
      ring
    simp only [mul_im, ofReal_im, ofReal_re, zero_mul, add_zero]
    rw [h]
    have hp := positive hn
    field_simp
  Φ := id
  Ψ := id
  left _ := rfl
  right _ := rfl
  smooth := differentiable_id
  inverseSmooth := differentiable_id
  symplectic z u v := by rw [fderiv_id]; rfl
  transverse x := by
    change ⟪base κ, scale n • pad x⟫ = 0
    rw [← Complex.coe_smul, inner_smul_right, orthogonal, mul_zero]

theorem normEncode {n : ℕ} (hn : 0 < n) (x : Row κ) :
    ‖encode (chart hn) x‖ = scale n * ‖x‖ := by
  change ‖scale n • pad x‖ = _
  rw [norm_smul, Real.norm_of_nonneg (positive hn).le, isometry]

theorem regular {K : Set (Row κ)} (hk : IsCompact K) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n, ∀ x ∈ K, ‖encode (chart hn) x‖ < 1 := by
  obtain ⟨B, hb⟩ := hk.exists_bound_of_continuousOn (continuousOn_id (s := K))
  have h : Tendsto (fun n : ℕ => scale n * B) atTop (𝓝 0) := by
    have inv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_natCast_atTop_atTop.inv_tendsto_atTop
    simpa [scale] using ((inv.div_const 2).sqrt.mul_const B)
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one)] with n hB
  intro hn x hx
  rw [normEncode]
  exact (mul_le_mul_of_nonneg_left (hb x hx) (positive hn).le).trans_lt hB

/-- A concrete instance with no geometric or analytic assumptions on an
encoder. The Hamiltonian H is supplied on the finite canonical space. -/
theorem realization {K : Set (Row κ)} (hk : IsCompact K)
    {H : Row κ → ℝ} (smooth : SmoothNear K H) :
    ∀ᶠ n : ℕ in atTop, ∃ hn : 0 < n, ∃ m : ℕ,
      ∃ o : Fin m → Op (Row (Option κ)), ∃ f : Test (Fin m),
        (∀ x ∈ K, Represents (chart hn) o f H x) ∧
        (∀ J : ℕ, IsSelfAdjoint ((J : ℝ) • quantize (average o (n*J)) f)) ∧
        ∀ G : Row κ → ℝ, SmoothNear K G → ∃ g : Test (Fin m),
          (∀ J : ℕ, IsSelfAdjoint (quantize (average o (n*J)) g)) ∧
          ∀ T : Slab, ∀ ε : ℝ, 0 < ε → ∀ᶠ J : ℕ in atTop,
            ∀ Z, Trajectory (chart hn) K H Z T → ∀ t, t ∈ T.closed →
              experiment (chart hn) o J f g Z G t < ε := by
  filter_upwards [eventually_gt_atTop 0, regular hk] with n hn reg
  obtain ⟨m, o, ho, _, span⟩ := basis (Option κ)
  exact ⟨hn, m, o, fixed (chart hn) ho span hn contDiff_id hk (reg hn) smooth⟩

end Gravity.SpinStandard
