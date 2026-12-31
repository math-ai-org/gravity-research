module
public import Gravity.Base
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Scalar pulse measurements after taking the copy limit. -/
noncomputable section
@[expose] public section
namespace Gravity.ScalarProbe

abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

/-- The scalar energy along a momentum pulse p and a gradient pulse k.
The background, including the linear interference term, is arbitrary.
b = β·k and d = kᵀDk. -/
def energy (A b d p constant linear t : ℝ) :=
  constant + linear*t + (A*p^2 + 2*b*p + d)*t^2/2

def response (A b d p c l t : ℝ) :=
  (energy A b d p c l t + energy A b d p c l (-t) - 2*energy A b d p c l 0)/t^2

theorem central (A b d p c l t : ℝ) (ht : t ≠ 0) :
    response A b d p c l t = A*p^2 + 2*b*p + d := by
  unfold response energy
  field_simp
  ring

theorem separate (A b d c l m n t : ℝ) (ht : t ≠ 0) :
    response A 0 0 1 c l t = A ∧ response A b d 0 c m t = d ∧
    (response A b d 1 c n t - response A b d 0 c m t - response A 0 0 1 c l t)/2 = b := by
  simp only [central _ _ _ _ _ _ _ ht]
  constructor
  · ring
  constructor <;> ring

/-- Recover an off-diagonal entry by polarizing on two coordinate covectors. -/
theorem polarize (D : Mat) (i j : Fin 3) (symm : D i j = D j i) :
    let eval := fun (k : Fin 3 → ℝ) => ∑ a, ∑ b, D a b * k a * k b
    let e := fun (l a : Fin 3) => if a = l then (1:ℝ) else 0
    (eval (e i + e j) - eval (e i) - eval (e j))/2 = D i j := by
  simp [mul_add, Finset.sum_add_distrib, mul_ite]
  rw [symm]
  ring

theorem determinant (N r : ℝ) (q : Mat) (hr : 0 < r) (vol : q.det = r^2) :
    ((N*r) • q⁻¹).det = N^3*r := by
  rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_nonsing_inv, vol,
    Ring.inverse_eq_inv]
  field_simp

/-- The lapse is the unique positive fourth root. The positive determinant
and the normalized scalar kinetic coefficient remove the conformal ambiguity. -/
theorem reconstruct (N r A candidate : ℝ) (q D : Mat)
    (hn : 0 < N) (hr : 0 < r) (vol : q.det = r^2)
    (time : A = N/r) (space : D = (N*r) • q⁻¹)
    (pos : 0 < candidate) (fourth : candidate^4 = A * D.det) :
    candidate = N ∧ candidate/A = r ∧ (candidate*r) • D⁻¹ = q := by
  have same : candidate = N := by
    apply (pow_left_inj₀ pos.le hn.le (by norm_num : 4 ≠ 0)).mp
    rw [fourth,time,space, determinant N r q hr vol]
    field_simp
  have unit : IsUnit q.det := by rw [vol]; exact isUnit_iff_ne_zero.mpr (by positivity)
  have nonzero : N*r ≠ 0 := by positivity
  have inv : D⁻¹ = (N*r)⁻¹ • q := by
    apply Matrix.inv_eq_right_inv
    rw [space, Matrix.smul_mul, Matrix.mul_smul, Matrix.nonsing_inv_mul q unit,
      smul_smul, mul_inv_cancel₀ nonzero, one_smul]
  rw [same, time, inv, smul_smul, mul_inv_cancel₀ nonzero, one_smul]
  simp [hn.ne']

end Gravity.ScalarProbe
