module
public import Gravity.ClockCovariance
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! Explicit canonical coordinates, with X = a† + a and P = i(a† - a).
The covariance of (X,P)/√2 therefore tends to D/2. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockBoson
open ClockTruncation ClockFock ClockPackets Module Filter Topology Complex
open scoped ComplexInnerProductSpace ComplexConjugate

variable {σ : Type} [Fintype σ] [DecidableEq σ]

open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

abbrev Phase (σ : Type) := σ ⊕ σ

def symplectic (σ : Type) [DecidableEq σ] : Matrix (Phase σ) (Phase σ) ℂ :=
  fromBlocks 0 1 (-1) 0

def frame (σ : Type) [DecidableEq σ] : Matrix (Phase σ) σ ℂ :=
  fromRows 1 (I • (1 : Matrix σ σ ℂ))

omit [Fintype σ] in
theorem skew : (symplectic σ)ᴴ = -symplectic σ := by
  ext i j
  cases i <;> cases j <;> simp [symplectic, Matrix.one_apply, eq_comm]

omit [Fintype σ] in
theorem alternating : (symplectic σ)ᵀ = -symplectic σ := by
  ext i j
  cases i <;> cases j <;> simp [symplectic, Matrix.one_apply, eq_comm]

theorem square : symplectic σ * symplectic σ = -1 := by
  rw [symplectic, fromBlocks_multiply]
  ext i j
  cases i <;> cases j <;> simp [Matrix.one_apply]

theorem frameNorm : (frame σ)ᴴ * frame σ = (2:ℂ) • (1 : Matrix σ σ ℂ) := by
  rw [frame, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows,
    conjTranspose_one, conjTranspose_smul, conjTranspose_one, star_def, conj_I,
    Matrix.one_mul, Matrix.smul_mul, Matrix.one_mul, smul_smul, neg_mul, I_mul_I, neg_neg,
    one_smul, two_smul]

theorem frameForm : frame σ * (frame σ)ᴴ = 1 - I • symplectic σ := by
  rw [frame, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromRows_mul_fromCols,
    conjTranspose_one, conjTranspose_smul, conjTranspose_one, star_def, conj_I,
    Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul,
    smul_smul, mul_neg, I_mul_I, neg_neg, one_smul]
  ext i j
  cases i <;> cases j <;> simp [symplectic, Matrix.one_apply]

abbrev Cov (σ : Type) := Matrix (Phase σ) (Phase σ) ℂ

def gram (v : Vec σ) (i j : Phase σ) :=
  (⟪centered v (field (frame σ) i v),centered v (field (frame σ) j v)⟫).re

theorem canonical {D : Cov σ} (hp : D.PosSemidef) (hs : Dᵀ = D)
    (p : D * symplectic σ * D = symplectic σ) (i j : Phase σ) :
    Tendsto (fun k => gram (squeezed D (frame σ) k) i j) atTop (𝓝 (D i j).re) :=
  covarianceLimit hp hs p skew alternating square frameNorm frameForm i j

theorem normalizedRows (v : Vec σ) (hv : ‖v‖ = 1) :
    ∃ u : Family σ, Tracks u (amplitudes v) ∧ ∀ᶠ N in atTop, ‖u N‖ = 1 := by
  obtain ⟨w,hw⟩ := realize v
  have h : Tendsto (fun N => ‖w N‖) atTop (𝓝 1) := by
    have t := innerLimit hw hw
    change Tendsto _ _ (𝓝 (pairing (amplitudes v) (amplitudes v))) at t
    rw [← overlap, inner_self_eq_norm_sq_to_K, hv] at t
    have q := t.norm.sqrt
    simpa only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_one, one_pow, norm_one, Real.sqrt_one,
      norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _),
      Real.sqrt_sq (norm_nonneg _)] using q
  refine ⟨fun N => ‖w N‖⁻¹ • w N, ?_, ?_⟩
  · simpa only [inv_one, ofReal_one, one_smul] using realScale hw (h.inv₀ one_ne_zero)
  · filter_upwards [h.eventually (lt_mem_nhds zero_lt_one)] with N hn
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hn.ne']

end Gravity.ClockBoson
