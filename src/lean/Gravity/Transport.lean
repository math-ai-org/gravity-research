module
public import Gravity.Base
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Basic.Complex.Basic

/-! Section 2.2 and Appendix F. Singlet calibration, affine kernel,
changes of auxiliary origin and the marked determinant. -/
noncomputable section
@[expose] public section
namespace Gravity.Transport

/-- The triplet eigenvalue of the isotropic density cannot be one
because the singlet eigenvalue is nonnegative. -/
theorem isotropic (r : ℝ) (positive : 0 ≤ (1-3*r)/4)
    (pure : ((1+r)/4)^2 = (1+r)/4) :
    r = -1 ∧ (1-3*r)/4 = 1 := by
  have h : (1+r)*(3-r) = 0 := by nlinarith
  have hz := (mul_eq_zero.mp h).resolve_right (by linarith)
  constructor <;> linarith

def frame (s : Fin 4 → ℝ) (i j : Fin 4) := if i = j then s i else 0

/-- Cyclic elimination does not require a symmetric connection. -/
theorem cyclic (a b c u v w : ℝ)
    (h1 : a+b = u) (h2 : b+c = v) (h3 : c+a = w) :
    2*a = u-v+w := by linarith

/-- In a diagonal orthonormal frame the homogeneous affine system
has only projective solutions. X is the first trace. -/
theorem affineKernel (s X Y : Fin 4 → ℝ) (K : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hs : ∀ i, s i ^ 2 = 1)
    (trace : ∀ k, (∑ i, s i * K i i k) = X k)
    (eqn : ∀ i j k, K i j k + K j k i = frame s i k*Y j + frame s i j*X k) :
    X = Y ∧ ∀ i j k, K i j k = frame s i k * X j := by
  have sym : ∀ i j, frame s i j = frame s j i := by
    intro i j
    by_cases h : i = j
    · rw [h]
    · simp [frame, h, Ne.symm h]
  have sol (i j k : Fin 4) :
      2*K i j k = frame s i k*(Y j+X j) +
        frame s i j*(X k-Y k) + frame s j k*(Y i-X i) := by
    have a := cyclic _ _ _ _ _ _ (eqn i j k) (eqn j k i) (eqn k i j)
    rw [sym j i, sym k j, sym k i] at a
    linarith
  have equal : X = Y := by
    funext k
    have term (i : Fin 4) :
        2*(s i*K i i k) = (if i = k then 2*Y k else 0) + (X k-Y k) := by
      by_cases e : i = k
      · subst i
        have a := sol k k k
        simp [frame] at a
        simp
        linear_combination s k*a + (2*Y k+X k-Y k)*(hs k)
      · have a := sol i i k
        simp [frame, e] at a
        simp [e]
        linear_combination s i*a + (X k-Y k)*(hs i)
    have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => term i)
    rw [← Finset.mul_sum, trace k, Finset.sum_add_distrib] at h
    simp at h
    linarith
  refine ⟨equal, ?_⟩
  intro i j k
  have a := sol i j k
  rw [← equal] at a
  linarith

/-- Replacing z by z-a in the quadratic polynomial cannot affect an
origin-independent reading. Only impose the shift law for sources
in the range of H. This includes every admissible b of the degenerate
transport form, without imposing the law on its four null directions. -/
theorem recenter {V : Type} [AddCommGroup V] (H : V → V)
    (pair : V → V → ℝ) (F : V → ℝ) (zero : F 0 = 0)
    (shift : ∀ b ∈ Set.range H, ∀ a, F b = F (b - H a) - pair b a + pair (H a) a / 2)
    (b a : V) (solve : H a = b) :
    F b = -pair b a / 2 := by
  rw [shift b ⟨a, solve⟩ a, solve, sub_self, zero]
  ring

/-- If a source couples to a null direction, recentering along that
direction would change only the constant term. -/
theorem kernelObstruction {V : Type} [AddCommGroup V] (H : V → V)
    (pair : V → V → ℝ) (F : V → ℝ) (b a : V)
    (null : H a = 0) (zero : pair 0 a = 0) (coupled : pair b a ≠ 0) :
    F b ≠ F (b - H a) - pair b a + pair (H a) a / 2 := by
  rw [null, sub_zero, zero]
  intro h
  apply coupled
  linarith

/-- For a symmetric form, the stationary value is independent of
the chosen preimage and supplies the entire shift law on the range. -/
theorem originLaw {V : Type} [AddCommGroup V] (H : V →+ V)
    (pair : V →+ V →+ ℝ) (symm : ∀ x y, pair (H x) y = pair (H y) x)
    (F : V → ℝ) (zero : F 0 = 0) :
    (∀ b ∈ Set.range H, ∀ a, F b = F (b - H a) - pair b a + pair (H a) a / 2) ↔
    ∀ x, F (H x) = -pair (H x) x / 2 := by
  constructor
  · intro shift x
    exact recenter H (fun b => pair b) F zero shift (H x) x rfl
  · intro value b hb a
    obtain ⟨x, rfl⟩ := hb
    rw [← map_sub, value, value, map_sub H, map_sub pair,
      AddMonoidHom.sub_apply, map_sub, map_sub, symm a x]
    ring

/-- A response exists even if H is singular. The auxiliary preimage
may be chosen arbitrarily because symmetry removes its null component. -/
theorem originExists {V : Type} [AddCommGroup V] (H : V →+ V)
    (pair : V →+ V →+ ℝ) (symm : ∀ x y, pair (H x) y = pair (H y) x) :
    ∃ F : V → ℝ, F 0 = 0 ∧
      ∀ b ∈ Set.range H, ∀ a, F b = F (b - H a) - pair b a + pair (H a) a / 2 := by
  let F := fun b => -pair b (Function.invFun H b) / 2
  have zero : F 0 = 0 := by simp [F]
  refine ⟨F, zero, (originLaw H pair symm F zero).mpr ?_⟩
  intro x
  have solve : H (Function.invFun H (H x)) = H x := Function.invFun_eq ⟨x, rfl⟩
  dsimp [F]
  rw [symm x (Function.invFun H (H x)), solve]

open Matrix

/-- Expand a single marked column direction. Works also for indefinite
forms, provided the scalar-shift directions have been removed. -/
theorem marked {n : Type} [Fintype n] [DecidableEq n]
    (R : Matrix n n ℂ) (U : Matrix n Unit ℂ) (V : Matrix Unit n ℂ)
    (h : R.det ≠ 0) :
    (R+U*V).det/R.det = 1+(V*R⁻¹*U) () () := by
  rw [Matrix.det_add_mul U V (isUnit_iff_ne_zero.mpr h), mul_div_cancel_left₀ _ h,
    Matrix.det_unique]
  simp

/-- A purely imaginary row mark reads the real part of a quadratic
form directly. The one-column matrix d holds the linear coefficient. -/
theorem record {n : Type} [Fintype n] [DecidableEq n]
    (R : Matrix n n ℂ) (d : Matrix n Unit ℂ) (h : R.det ≠ 0) :
    ((R+d*((-Complex.I) • dᵀ)).det/R.det).im/2 =
      -((dᵀ*R⁻¹*d) () ()).re / 2 := by
  rw [marked _ _ _ h, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_apply]
  simp

end Gravity.Transport
