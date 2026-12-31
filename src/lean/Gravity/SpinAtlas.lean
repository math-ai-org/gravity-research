module
public import Gravity.SpinStretch

noncomputable section
@[expose] public section
namespace Gravity.SpinAtlas
open SpinRows SpinChart Filter Set
open scoped Topology ComplexInnerProductSpace ComplexConjugate ContDiff

open SpinMotion SpinStretch SpinMixer SpinCompact
variable {κ τ : Type} [Fintype κ] [Fintype τ] {n : ℕ}

abbrev Sites (κ τ : Type) := Bool × Slots κ τ

def put : Row κ →L[ℝ] Row (Slots κ τ) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => WithLp.toLp 2 fun i => match i with
      | some (.inl (false,j)) => x j
      | _ => 0
    map_add' x y := PiLp.ext fun i => by
      rcases i with _|⟨⟨(_|_),j⟩|k⟩ <;> simp
    map_smul' c x := PiLp.ext fun i => by
      rcases i with _|⟨⟨(_|_),j⟩|k⟩ <;> simp }

def get : Row (Slots κ τ) →L[ℝ] Row κ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => WithLp.toLp 2 fun j => z (pos j)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

def pad : Row κ →L[ℝ] Row (Sites κ τ) := incl.comp put
def read : Row (Sites κ τ) →L[ℝ] Row κ := get.comp (side false)
def ref (κ τ : Type) [Fintype κ] [Fintype τ] : Row (Sites κ τ) :=
  incl (SpinStandard.base _)

theorem retract (x : Row κ) : read (pad (τ := τ) x) = x := rfl

theorem pairIncl (x : Row (Slots κ τ)) (y : Row (Sites κ τ)) :
    ⟪incl x,y⟫ = ⟪x,side false y⟫ := by
  have u := SpinMixer.inner x 0 (side false y) (side true y)
  rw [SpinMixer.split,inner_zero_left,add_zero] at u
  exact u

theorem pairing (x : Row κ) (y : Row (Sites κ τ)) : ⟪pad x,y⟫ = ⟪x,read y⟫ := by
  change ⟪incl (put x),y⟫ = _
  rw [pairIncl,PiLp.inner_apply,Fintype.sum_option,Fintype.sum_sum_type,Fintype.sum_prod_type,
    Fintype.sum_bool,PiLp.inner_apply]
  have z : put x (none : Slots κ τ) = 0 := rfl
  have m (j : κ) : put (τ := τ) x (some (.inl (true,j))) = 0 := rfl
  have l (i : τ) : put x (some (.inr i)) = 0 := rfl
  simp only [z,m,l,inner_zero_left,Finset.sum_const_zero,zero_add,add_zero]
  rfl

theorem norm (x : Row κ) : ‖pad (τ := τ) x‖ = ‖x‖ := by
  have h := pairing x (pad (τ := τ) x)
  rw [retract,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (Complex.ofReal_injective (by simpa only [Complex.ofReal_pow] using! h))

theorem reference : ‖ref κ τ‖ = 1 := by
  have h : ⟪ref κ τ,ref κ τ⟫ = ⟪SpinStandard.base ((Bool × κ) ⊕ τ),
      SpinStandard.base ((Bool × κ) ⊕ τ)⟫ := pairIncl _ _
  rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,SpinStandard.normBase] at h
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (Complex.ofReal_injective (by simpa only [Complex.ofReal_pow] using! h))

theorem transverse {z : Row (Sites κ τ)} (h : SpinSwap.Plane none z) : ⟪ref κ τ,z⟫ = 0 := by
  have e : side false z none = 0 := h false
  rw [ref,pairIncl,PiLp.inner_apply,Fintype.sum_option]
  simp [SpinStandard.base,e]

theorem admissible (a l : κ → ℝ) (h : ∀ j, a j ≠ 0) :
    SpinCompact.Maps (transform (τ := τ) a l h) none :=
  ⟨fun _ e => e, fun _ e => e⟩

def Columns (C : Chart (Row κ) (Sites κ τ) n) (a b l : κ → ℝ) :=
  ∀ᶠ x in 𝓝 0, encode C x =
    incl (WithLp.toLp 2 fun i : Slots κ τ => match i with
      | some (.inl (false,j)) => Complex.mk (a j * (x j).re) (b j * (x j).im)
      | some (.inl (true,j)) => ((l j * (x j).im : ℝ) : ℂ)
      | _ => 0)

structure Calibrated (κ τ : Type) [Fintype κ] [Fintype τ] (n : ℕ) (a b l : κ → ℝ) where
  chart : Chart (Row κ) (Sites κ τ) n
  vector : chart.e = ref κ τ
  form : ∀ u v, chart.form u v = ⟪u,v⟫.im
  smooth : ContDiff ℝ ∞ chart.Ψ
  near : Columns chart a b l
  small : ∀ x, SpinStandard.scale n * ‖x‖ ≤ 1/2 → ‖encode chart x‖ < 3/4
  final : ∀ z, 3/4 ≤ ‖z‖ → chart.Φ z = z


theorem build (τ : Type) [Fintype τ] (h : 0 < n) (a b l : κ → ℝ)
    (cal : ∀ j, 2 * a j * b j = (n:ℝ)⁻¹) :
    Nonempty (Calibrated κ τ n a b l) := by
  let d := SpinStandard.scale n
  have hd : 0 < d := SpinStandard.positive h
  have scale : (n:ℝ)⁻¹ = 2*d^2 := by
    unfold d
    rw [SpinStandard.scale,
      Real.sq_sqrt (by positivity)]
    ring
  have k (j : κ) : a j * b j = d^2 := by linarith [cal j]
  have nz (j : κ) : a j ≠ 0 := left_ne_zero_of_mul (by rw [k]; positivity : a j * b j ≠ 0)
  let u := fun j => a j / d
  let v := fun j => l j / d
  have hu (j : κ) : u j ≠ 0 := div_ne_zero (nz _) hd.ne'
  let A : Linear (Slots κ τ) := transform u v hu
  obtain ⟨M,s,w,t⟩ := SpinCompact.calibrated A none (admissible u v hu)
  let C : Chart (Row κ) (Sites κ τ) n := {
    e := ref κ τ
    unit := reference
    form := fun x y => ⟪x,y⟫.im
    T := d • pad
    R := d⁻¹ • read
    retract := fun x => by
      change d⁻¹ • read (τ := τ) (d • pad x) = _
      rw [map_smul,inv_smul_smul₀ hd.ne',retract]
    pairing := fun x y => by
      change 2 * ⟪d • pad x, y⟫.im = (n : ℝ)⁻¹ * ⟪x,d⁻¹ • read y⟫.im
      rw [← Complex.coe_smul,inner_smul_left,pairing,← Complex.coe_smul,inner_smul_right,
        Complex.conj_ofReal,scale]
      simp only [Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,add_zero]
      field_simp
    Φ := M.run
    Ψ := M.back
    left := M.left
    right := M.right
    smooth := M.smooth.differentiable (by simp)
    inverseSmooth := M.reverse.differentiable (by simp)
    symplectic := M.form
    transverse := fun x => transverse (w _ (by
      change SpinSwap.Plane none (d • pad (τ := τ) x)
      intro i
      rw [PiLp.smul_apply,show pad (τ := τ) x (i,none) = 0 by cases i <;> rfl,smul_zero])) }
  refine ⟨C,rfl,fun _ _ => rfl,M.reverse,?_,?_,s⟩
  · have f : Tendsto (fun x : Row κ => d • put (τ := τ) x) (𝓝 0) (𝓝 0) := by
      simpa using! (d • put (κ := κ) (τ := τ)).continuous.tendsto 0
    filter_upwards [f.eventually t] with x hx
    change M.run (d • incl (put x)) = _
    rw [← map_smul,hx]
    apply congrArg incl
    apply PiLp.ext
    rintro (_|⟨⟨(_|_),j⟩|i⟩)
    · change (d • put (τ := τ) x) none = 0
      rw [PiLp.smul_apply,show put (τ := τ) x none = 0 from rfl,smul_zero]
    · change q (u j) (v j) (d • x j) (d • (0:ℂ)) = _
      apply Complex.ext
      · simp [q,u]
        field_simp
      simp [q,u]
      have p := nz j
      field_simp
      nlinarith only [congrArg (fun r => r * (x j).im) (k j)]
    · change p (v j) (d • x j) (d • (0:ℂ)) = _
      apply Complex.ext <;> simp [p,v]
      field_simp
    change (d • put (τ := τ) x) (spare i) = 0
    rw [PiLp.smul_apply,show put (τ := τ) x (spare i) = 0 from rfl,smul_zero]
  intro x hx
  apply SpinMotion.bounded s
  change ‖d • pad (τ := τ) x‖ < _
  rw [norm_smul,Real.norm_of_nonneg hd.le,norm]
  exact lt_of_le_of_lt hx (by norm_num)

end Gravity.SpinAtlas
