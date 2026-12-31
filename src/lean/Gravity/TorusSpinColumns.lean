module
public import Gravity.TorusSpinModes

noncomputable section
@[expose] public section
namespace Gravity.TorusSpinColumns
open SpinRows SpinChart Filter Set
open scoped Topology ComplexInnerProductSpace ComplexConjugate ContDiff

open TorusModes SpinMatch SpinRecord TorusSamples SpinContinuum TorusSpinModes
open TorusCalibration (profile selected Q)
variable {m : ℕ} (g : ℝ) (j : low m)
def scale := TorusCalibration.factor g m j / (Real.sqrt 2 * Q m j)
def position := -(((profile g).a m j : ℂ) • vertex j)
def momentum := (-Complex.I * (scale g j : ℂ)) • edge j

theorem split (s : selected m j) :
    (profile g).b m j = scale g j * corr j ∧
    (profile g).l m j = scale g j * width j := by
  have p : 0 < Q m j := lt_of_lt_of_le (by norm_num) (TorusIncidence.bounds j s.1).1
  have t : 0 < (rows m:ℝ) := by exact_mod_cast TorusScheme.rowPos m
  simp only [profile,s,ite_true,scale,corr]
  constructor
  · field_simp
  have e : Real.sqrt (1 / (2 * Q m j^2) - 1 / (2 * (rows m:ℝ)^2)) =
      width j / (Real.sqrt 2 * Q m j) := by
    have w := widthPos j s.1
    refine (Real.sqrt_eq_iff_eq_sq (by
      have h : Q m j < (rows m:ℝ) := (TorusIncidence.bounds j s.1).2
      exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by nlinarith)))
      (by positivity)).mpr ?_
    have b : 0 < 1 - (corr j)^2 := Real.sqrt_pos.mp w
    rw [div_pow,mul_pow,Real.sq_sqrt (by norm_num),width,Real.sq_sqrt b.le,corr]
    field_simp
  rw [e]
  ring

theorem first :
    position g j = ((profile g).a m j : ℂ) • one j := by rw [position,one,smul_neg]

theorem second (s : selected m j) :
    momentum g j = (Complex.I * (profile g).b m j) • one j +
      ((profile g).l m j : ℂ) • two j := by
  have p : (width j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (widthPos j s.1).ne'
  obtain ⟨u,v⟩ := split g j s
  rw [momentum,u,v,Complex.ofReal_mul,Complex.ofReal_mul,one,two,smul_smul,
    mul_assoc,mul_div_cancel₀ _ p]
  module

theorem pair (hg : g ≠ 0) (s : selected m j) :
    ⟪position g j,momentum g j⟫ = Complex.I / (2 * (rows m : ℂ)) := by
  rw [first,second g j s,inner_smul_left,inner_add_right,inner_smul_right,inner_smul_right,
    TorusSpinModes.first,cross _ _ s.1,Complex.conj_ofReal,ite_eq_left rfl,mul_one,mul_zero,add_zero]
  have h : 2 * (profile g).a m j * (profile g).b m j = (rows m:ℝ)⁻¹ :=
    TorusCalibration.pair hg m j
  have w := congrArg Complex.ofReal h
  push_cast at w
  rw [div_mul_eq_div_div,div_eq_mul_inv _ (rows m : ℂ),← w]
  ring

end Gravity.TorusSpinColumns
