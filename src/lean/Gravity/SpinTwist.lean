module
public import Gravity.SpinStandard
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
@[expose] public section
namespace Gravity.SpinTwist
open SpinRows SpinChart Filter Set
open scoped Topology ComplexInnerProductSpace ComplexConjugate ContDiff

variable {σ : Type} [Fintype σ]

/-! A compactly supported phase rotation with a common angle depending
on the weighted squared norm. Differentiating this angle contributes
two opposite terms in the symplectic form. -/
def coord (i : σ) : Row σ →L[ℝ] ℂ := PiLp.proj 2 (fun _ : σ => ℂ) i
def level (w : σ → ℝ) (x : Row σ) := ∑ i, w i * ‖x i‖^2
def slope (w : σ → ℝ) (x v : Row σ) := ∑ i, w i * (2 * (v i * conj (x i)).re)
def unit (a : ℝ) := Complex.exp (a * Complex.I)
def turn (w : σ → ℝ) (f : ℝ → ℝ) (x : Row σ) : Row σ :=
  WithLp.toLp 2 fun i => unit (w i * f (level w x)) * x i

variable (w : σ → ℝ) {f : ℝ → ℝ} (d : ContDiff ℝ ∞ f)

theorem value (f : ℝ → ℝ) (x : Row σ) (i : σ) :
    turn w f x i = unit (w i * f (level w x)) * x i := rfl

theorem preserve (f : ℝ → ℝ) (x : Row σ) : level w (turn w f x) = level w x := by
  simp only [level,value,unit,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]

theorem undo (f : ℝ → ℝ) (x : Row σ) : turn w (-f) (turn w f x) = x := by
  ext i : 1
  simp only [value,Pi.neg_apply,preserve,unit,mul_neg,Complex.ofReal_neg,neg_mul,
    ← mul_assoc,← Complex.exp_add,neg_add_cancel,Complex.exp_zero,one_mul]

theorem regular : ContDiff ℝ ∞ (level w) :=
  ContDiff.sum fun i _ => (contDiff_const (c := w i)).mul
    (ContDiff.norm_sq ℂ (coord i).contDiff)

include d
theorem smooth : ContDiff ℝ ∞ (turn w f) := by
  refine (contDiff_piLp 2).mpr fun i => ?_
  exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
    (d.comp (regular w)))).mul contDiff_const).cexp.mul (coord i).contDiff

omit d in
theorem rate {x : ℝ → Row σ} {t : ℝ} {v : Row σ} (h : HasDerivAt x v t) :
    HasDerivAt (fun r => level w (x r)) (slope w (x t) v) t := by
  apply HasDerivAt.fun_sum
  intro i _
  have c : HasDerivAt (fun r => x r i) (v i) t :=
    (coord i).hasFDerivAt.comp_hasDerivAt _ h
  exact c.norm_sq.const_mul _

def change (w : σ → ℝ) (f : ℝ → ℝ) (x v : Row σ) :=
  deriv f (level w x) * slope w x v

theorem differential (x v : Row σ) (i : σ) :
    fderiv ℝ (turn w f) x v i = unit (w i * f (level w x)) *
      (v i + (w i * change w f x v : ℝ) * Complex.I * x i) := by
  let y := fun r : ℝ => x + r • v
  have h : HasDerivAt y v 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have e : y 0 = x := by simp [y]
  have u : HasDerivAt (fun r => y r i) (v i) 0 :=
    (coord i).hasFDerivAt.comp_hasDerivAt _ h
  have k := (((d.differentiable (by simp) _).hasDerivAt).comp 0 (rate w h)).const_mul (w i)
  have a := ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt _ k).mul_const Complex.I).cexp.fun_mul u
  have b := (coord i).hasFDerivAt.comp_hasDerivAt _
    (((smooth w d).differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt_of_eq 0 h e.symm)
  refine (b.unique a).trans ?_
  simp only [Function.comp_apply,e,unit,change,Complex.ofRealCLM_apply]
  ring


omit d in
theorem pair (x u v : ℂ) (a b c w : ℝ) :
    2 * (unit a * (v + ((w*c : ℝ):ℂ) * Complex.I * x) *
      conj (unit a * (u + ((w*b : ℝ):ℂ) * Complex.I * x))).im =
    2 * (v * conj u).im + c * (w * (2 * (u * conj x).re)) -
      b * (w * (2 * (v * conj x).re)) := by
  have e : unit a * conj (unit a) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,unit,Complex.norm_exp_ofReal_mul_I,one_pow,
      Complex.ofReal_one]
  rw [map_mul,mul_mul_mul_comm,e,one_mul]
  simp only [Complex.mul_im,Complex.mul_re,Complex.add_re,Complex.add_im,Complex.conj_re,
    Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  ring

theorem symplectic (x u v : Row σ) :
    omega (fderiv ℝ (turn w f) x u) (fderiv ℝ (turn w f) x v) = omega u v := by
  simp only [omega,PiLp.inner_apply,RCLike.inner_apply,Complex.im_sum,Finset.mul_sum,
    differential w d,pair,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  simp only [← Finset.mul_sum]
  change 2 * _ + change w f x v * slope w x u - change w f x u * slope w x v = _
  unfold change
  ring

end Gravity.SpinTwist
