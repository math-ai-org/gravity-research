module
public import Gravity.TorusIncidence

noncomputable section
@[expose] public section
namespace Gravity.TorusCalibration
open SpinRows SpinChart Filter Set
open scoped Topology ComplexInnerProductSpace ComplexConjugate ContDiff

open SpinContinuum TorusModes TorusScheme
open TorusIncidence (bounds)
open scoped Real

/-! Appendix A in an adapted real mode basis. The last three
directions in each nonzero frequency block carry the two tensor
polarizations and the scalar. -/
def selected (m : ℕ) (j : low m) := j.val.1 ≠ 0 ∧ 8 ≤ j.val.2.val
instance (m : ℕ) (j : low m) : Decidable (selected m j) := by unfold selected;infer_instance

def factor (g : ℝ) (m : ℕ) (j : low m) := if j.val.2 = 10 then 1 else 2*g
def Q (m : ℕ) (j : low m) := TorusIncidence.frequency j

def profile (g : ℝ) : Profile where
  a m j := if selected m j then 1 / (Real.sqrt 2 * factor g m j)
    else SpinStandard.scale (rows m)
  b m j := if selected m j then factor g m j / (Real.sqrt 2 * rows m)
    else SpinStandard.scale (rows m)
  l m j := if selected m j then factor g m j *
      Real.sqrt (1 / (2 * Q m j ^ 2) - 1 / (2 * (rows m : ℝ)^2)) else 0

variable {g : ℝ} (h : g ≠ 0) (m : ℕ) (j : low m)
include h
theorem nonzero : factor g m j ≠ 0 := by unfold factor;split <;> simp [h]

theorem pair : 2 * (profile g).a m j * (profile g).b m j = (rows m:ℝ)⁻¹ := by
  have nz := nonzero h m j
  have b : 0 < (rows m:ℝ) := by exact_mod_cast rowPos m
  by_cases s : selected m j
  · simp only [profile,s,ite_true]
    field_simp
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  simp only [profile,s,ite_false]
  rw [mul_assoc,← sq,SpinStandard.scale,Real.sq_sqrt (by positivity)]
  ring

omit h in
theorem norms (s : selected m j) :
    ((profile g).a m j)^2 = 1 / (2 * (factor g m j)^2) ∧
    ((profile g).b m j)^2 + ((profile g).l m j)^2 = (factor g m j)^2 / (2 * Q m j ^ 2) := by
  have n : 0 < (rows m:ℝ) := by exact_mod_cast rowPos m
  have k := bounds j s.1
  have p : 0 < Q m j := lt_of_lt_of_le (by norm_num) k.1
  have q : Q m j < (rows m:ℝ) := k.2
  have r : 0 ≤ 1 / (2 * Q m j ^ 2) - 1 / (2 * (rows m : ℝ)^2) := by
    apply sub_nonneg.mpr
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  simp only [profile,s,ite_true,div_pow,one_pow,mul_pow,Real.sq_sqrt
    (show (0:ℝ) ≤ 2 by norm_num),Real.sq_sqrt r,true_and]
  ring

@[implicit_reducible] def coding (extra : ℕ → ℕ) (U : ∀ m, Modes m ≃ₗᵢ[ℂ] Modes m) (h : g ≠ 0) : Coding (profile g) where
  extra := extra
  axes := U
  pair := pair h

end Gravity.TorusCalibration
