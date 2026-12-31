module
public import Gravity.Information
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! A real matrix logarithm near the identity. The inverse is
taken on the full matrix algebra, including nondiagonal variations.
Scaling a normalized matrix by its dimension changes only the
scalar part of the recovered generator. -/
noncomputable section
@[expose] public section
namespace Gravity.GraphLog
open NormedSpace Filter
open scoped Topology ContDiff

section
variable {E : Type} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]

theorem smooth (x : E) : ContDiffAt ℝ ∞ exp x := (exp_analytic (𝕂 := ℝ) x).contDiffAt

theorem derivative : HasStrictFDerivAt exp
    (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) (0 : E) := hasStrictFDerivAt_exp_zero

def logarithm : E → E :=
  HasStrictFDerivAt.localInverse exp (ContinuousLinearEquiv.refl ℝ E) 0 derivative

theorem left : ∀ᶠ x : E in 𝓝 0, logarithm (exp x) = x :=
  derivative.eventually_left_inverse

theorem right : ∀ᶠ y : E in 𝓝 1, exp (logarithm y) = y := by
  simpa only [exp_zero,logarithm] using (derivative (E := E)).eventually_right_inverse

theorem localSmooth : ∀ᶠ y : E in 𝓝 1, ContDiffAt ℝ 1 logarithm y := by
  have e : ContDiffAt ℝ 1 logarithm (exp (0:E)) :=
    ((smooth (0:E)).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).to_localInverse
      derivative.hasFDerivAt one_ne_zero
  rw [exp_zero] at e
  exact e.eventually (by simp)

variable [NormedAlgebra ℚ E]

omit [CompleteSpace E] in
theorem scalar (r : ℝ) :
    exp (r • (1:E)) = Real.exp r • (1:E) := by
  have e := map_exp (algebraMap ℝ E) (continuous_algebraMap ℝ E) r
  rw [Real.exp_eq_exp_ℝ]
  simpa only [Algebra.algebraMap_eq_smul_one] using e.symm

theorem shift (x : E) (r : ℝ) :
    exp (x + r • (1:E)) = Real.exp r • exp x := by
  rw [exp_add_of_commute ((Commute.one_right x).smul_right r),scalar,mul_smul_comm,mul_one]
end

open scoped Matrix.Norms.Operator
open scoped Matrix

abbrev Mat (ι : Type) := Matrix ι ι ℝ
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def size (ι : Type) [Fintype ι] := (Fintype.card ι : ℝ)
def normalized (A : Mat ι) := (exp A).trace⁻¹ • exp A
def offset (A : Mat ι) := Real.log (size ι / (exp A).trace)
def read (C : Mat ι) := logarithm (size ι • C)

theorem smoothExp (A : Mat ι) : ContDiffAt ℝ ∞ (exp : Mat ι → Mat ι) A := smooth A

theorem unitTrace (A : Mat ι) (h : 0 < (exp A).trace) :
    (normalized A).trace = 1 := by
  rw [normalized,Matrix.trace_smul,smul_eq_mul,inv_mul_cancel₀ h.ne']

theorem shiftExp [Nonempty ι] (A : Mat ι) (h : 0 < (exp A).trace) :
    exp (A + offset A • (1:Mat ι)) = size ι • normalized A := by
  have n : 0 < size ι := by unfold size; positivity
  refine (shift A (offset A)).trans ?_
  rw [offset,Real.exp_log (div_pos n h),normalized,smul_smul,div_eq_mul_inv]
  rfl


def entry (i j : ι) : Mat ι →L[ℝ] ℝ := (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap

theorem smoothTrace : ContDiff ℝ ∞ (fun A : Mat ι => (exp A).trace) := by
  have e (A : Mat ι) : (exp A).trace = ∑ i, entry i i (exp A) := rfl
  have a : ContDiff ℝ ∞ (exp : Mat ι → Mat ι) := contDiff_iff_contDiffAt.mpr smoothExp
  simp only [e]
  fun_prop

theorem smoothState {A : Mat ι} (h : 0 < (exp A).trace) :
    ContDiffAt ℝ ∞ normalized A :=
  (smoothTrace.contDiffAt.inv h.ne').smul (smoothExp A)

variable [Nonempty ι]

omit [Nonempty ι] in
theorem traceZero : (exp (0:Mat ι)).trace = size ι := by
  rw [exp_zero,Matrix.trace_one]
  rfl

theorem regular : ∀ᶠ A : Mat ι in 𝓝 0, 0 < (exp A).trace ∧
    read (normalized A) = A + offset A • (1:Mat ι) ∧ ContDiffAt ℝ 1 read (normalized A) := by
  have n : 0 < size ι := by unfold size; positivity
  have p : 0 < (exp (0:Mat ι)).trace := traceZero.trans_gt n
  have d : ContinuousAt (fun A : Mat ι => offset A) 0 :=
    (continuousAt_const.div smoothTrace.continuous.continuousAt p.ne').log
      (div_pos n p).ne'
  have b : offset (0:Mat ι) = 0 := by rw [offset,traceZero,div_self n.ne',Real.log_one]
  have l : Tendsto (fun A : Mat ι => A + offset A • (1:Mat ι)) (𝓝 0) (𝓝 0) := by
    have h : ContinuousAt (fun A : Mat ι => A + offset A • (1:Mat ι)) 0 :=
      continuousAt_id.add (d.smul continuousAt_const)
    simpa only [b,zero_smul,add_zero] using! h.tendsto
  have a := l.eventually (left (E := Mat ι))
  have m : Tendsto (fun A : Mat ι => exp (A + offset A • (1:Mat ι))) (𝓝 0) (𝓝 1) := by
    simpa only [exp_zero,Function.comp_def] using! ((smoothExp (0:Mat ι)).continuousAt.tendsto.comp l)
  filter_upwards [a,m.eventually localSmooth,smoothTrace.continuous.continuousAt
    (lt_mem_nhds p)] with A ha hm hp
  have eq := shiftExp A hp
  have h : ContDiffAt ℝ 1 logarithm (size ι • normalized A) := by
    rw [← eq]
    exact hm
  refine ⟨hp,?_,h.comp (f := fun x : Mat ι => size ι • x) _ (by fun_prop)⟩
  rw [read,← eq]
  exact ha
end Gravity.GraphLog
