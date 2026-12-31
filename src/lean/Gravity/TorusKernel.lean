module
public import Gravity.TorusTranslation

/-! Inversion of a Hermitian Schwartz symbol on the covering space gives
a real integral of translations on the torus. No convolution or moment
formula for the filter is postulated. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusKernel
open TorusModes TorusGraph TorusTranslation ScalarLocalization MeasureTheory SpinFourier
open SpinWave Complex
open scoped Topology FourierTransform ComplexConjugate ContDiff

abbrev Symbol := Test (Fin 3)
def Hermitian (f : Symbol) := ∀ z, conj (f z) = f (-z)

def kernel (f : Symbol) (w : Patch) := ((𝓕 f) w).re
def moment (f : Symbol) := ∫ w : Patch, |kernel f w| * ‖w‖

theorem realTransform {f : Symbol} (h : Hermitian f) (w : Patch) :
    (kernel f w : ℂ) = (𝓕 f) w := by
  apply Complex.conj_eq_iff_re.mp
  rw [SchwartzMap.fourier_coe,Real.fourier_eq,← integral_conj]
  conv_rhs => rw [← integral_neg_eq_self]
  apply integral_congr_ae
  filter_upwards with y
  simp [Circle.smul_def,Real.fourierChar_apply,← Complex.exp_conj,h y,map_ofNat]

theorem integrable (f : Symbol) : Integrable (kernel f) :=
  (𝓕 f : Symbol).integrable.re

theorem finite (f : Symbol) : Integrable (fun w => |kernel f w| * ‖w‖) := by
  have e : Integrable (fun w => ‖(𝓕 f : Symbol) w‖ * ‖w‖) := by
    simpa only [pow_one,mul_comm] using (𝓕 f : Symbol).integrable_pow_mul volume 1
  have c : Continuous (kernel f) := (𝓕 f : Symbol).continuous.re
  refine e.mono (c.abs.mul continuous_norm).aestronglyMeasurable
    (Filter.Eventually.of_forall fun w => ?_)
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ |kernel f w| * ‖w‖),
    Real.norm_of_nonneg (by positivity : 0 ≤ ‖(𝓕 f : Symbol) w‖ * ‖w‖)]
  exact mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (norm_nonneg _)

theorem momentPos (f : Symbol) : 0 ≤ moment f := integral_nonneg fun _ => by positivity

theorem atScale (m : ℕ) (w : Patch) (j : Label) :
    phase ((m:ℝ)⁻¹ • w) j = scalar ((m:ℝ)⁻¹ • wave j).ofLp (freq w) := by
  simp only [phase,scalar,angle,freq,PiLp.smul_apply,smul_eq_mul]
  congr 3
  exact Finset.sum_congr rfl fun i _ => by ring

theorem inversion {f : Symbol} (h : Hermitian f) (m : ℕ) (j : Label) :
    (∫ w : Patch, (kernel f w : ℂ) * phase ((m:ℝ)⁻¹ • w) j) = f ((m:ℝ)⁻¹ • wave j) := by
  simp only [atScale,realTransform h,invert]
  rfl

def weighted (f : Symbol) (m : ℕ) (x : G) (w : Patch) :=
  kernel f w • translate ((m:ℝ)⁻¹ • w) x

theorem finiteVector (f : Symbol) (m : ℕ) (x : G) : Integrable (weighted f m x) := by
  have c : Continuous (kernel f) := (𝓕 f : Symbol).continuous.re
  have hv : Continuous (weighted f m x) :=
    c.smul ((cont x).comp (continuous_const_smul (m:ℝ)⁻¹))
  refine ((integrable f).norm.mul_const ‖x‖).mono hv.aestronglyMeasurable ?_
  filter_upwards with w
  rw [weighted,norm_smul,TorusTranslation.iso,Real.norm_of_nonneg (by positivity : 0 ≤ ‖kernel f w‖ * ‖x‖)]

def conv (f : Symbol) (m : ℕ) (x : G) : G := ∫ w, weighted f m x w

theorem component {f : Symbol} (h : Hermitian f) (m : ℕ) (x : G) (a : Slot) (j : Label) :
    conv f m x a j =
      (f ((m:ℝ)⁻¹ • wave j)).re * x a j +
      (f ((m:ℝ)⁻¹ • wave j)).im * x a (TorusGradient.reverse j) := by
  let L := (lp.evalCLM ℝ (fun _ : Label => ℝ) 2 j).comp
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Slot => H) a)
  let P : ℂ →L[ℝ] ℝ := (x a j) • Complex.reCLM +
    (x a (TorusGradient.reverse j)) • Complex.imCLM
  let z := fun w : Patch => (kernel f w : ℂ) * phase ((m:ℝ)⁻¹ • w) j
  have ez : Integrable z := by
    have hz : Continuous z := (𝓕 f : Symbol).continuous.re.ofReal.mul
      ((contPhase j).comp (continuous_const_smul (m:ℝ)⁻¹))
    refine (integrable f).mono hz.aestronglyMeasurable (Filter.Eventually.of_forall fun w => ?_)
    rw [show z w = _ from rfl,norm_mul,circle,mul_one,Complex.norm_real]
  have e : conv f m x a j = P (f ((m:ℝ)⁻¹ • wave j)) := by
    change L (∫ w, weighted f m x w) = _
    rw [← inversion h m j,← L.integral_comp_comm (finiteVector f m x),← P.integral_comp_comm ez]
    apply integral_congr_ae
    filter_upwards with w
    let p := phase ((m:ℝ)⁻¹ • w) j
    change kernel f w * (rotate ((m:ℝ)⁻¹ • w) (x a) j) =
      x a j * (↑(kernel f w) * p).re +
      x a (TorusGradient.reverse j) * (↑(kernel f w) * p).im
    rw [value,Complex.mul_re,Complex.mul_im]
    simp only [Complex.ofReal_re,Complex.ofReal_im,p]
    ring
  rw [e]
  rw [mul_comm _ (x a j),mul_comm _ (x a (TorusGradient.reverse j))]
  rfl


def Lipschitz (A : SpatialEnergy.Op G) (L : ℝ) :=
  ∀ (w : Patch) (x : G), ‖translate w (A x) - A (translate w x)‖ ≤ L * ‖w‖ * ‖x‖

theorem commutator (f : Symbol) {m : ℕ} (hm : 0 < m) {A : SpatialEnergy.Op G} {L : ℝ}
    (lip : Lipschitz A L) (x : G) :
    ‖conv f m (A x) - A (conv f m x)‖ ≤ moment f * L / m * ‖x‖ := by
  rw [conv,conv,← A.integral_comp_comm (finiteVector f m x),
    ← integral_sub (finiteVector f m (A x)) (A.integrable_comp (finiteVector f m x))]
  refine (norm_integral_le_of_norm_le
    (((finite f).mul_const (L / (m:ℝ))).mul_const ‖x‖) ?_).trans ?_
  · filter_upwards with w
    rw [weighted,weighted,map_smul,← smul_sub,norm_smul,Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (lip _ _) (abs_nonneg _)).trans_eq ?_
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (m:ℝ)⁻¹)]
    ring
  · rw [integral_mul_const,integral_mul_const,← mul_div_assoc]
    exact le_rfl

def base : Symbol :=
  (bump.hasCompactSupport.comp_left (g := Complex.ofReal) (by simp)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp bump.contDiff)

def derivativeSymbol (i : Fin 3) : Symbol :=
  let a := fun x : Patch => ((TorusGradient.unit * x i : ℝ) : ℂ) * Complex.I
  let c : ContDiff ℝ ∞ a :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_const (c := TorusGradient.unit) |>.mul
      (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i).contDiff)).mul contDiff_const
  let k : HasCompactSupport (base : Patch → ℂ) :=
    bump.hasCompactSupport.comp_left (g := Complex.ofReal) (by simp)
  (k.mul_left (f := a)).toSchwartzMap (c.mul (base.smooth _))

theorem baseValue (x : Patch) : base x = (bump x : ℂ) := rfl

theorem baseSym : Hermitian base := by
  intro z
  rw [baseValue,baseValue,bump.neg,Complex.conj_ofReal]

theorem derivativeValue (i : Fin 3) (x : Patch) :
    derivativeSymbol i x = ((TorusGradient.unit * x i : ℝ) : ℂ) * Complex.I * (bump x : ℂ) := rfl

theorem derivativeSym (i : Fin 3) : Hermitian (derivativeSymbol i) := by
  intro z
  simp [derivativeValue,bump.neg]

theorem filterIntegral {m : ℕ} (hm : 0 < m) (x : G) : smooth m x = conv base m x := by
  refine PiLp.ext fun a => lp.ext (funext fun j => ?_)
  rw [component baseSym,smoothApply,cut,applyMul,baseValue,TorusModes.symbol,ite_eq_right hm.ne']
  simp

theorem derivativeIntegral {m : ℕ} (hm : 0 < m) (i : Fin 3) (x : G) :
    TorusGraph.derivative i m x = (m:ℝ) • conv (derivativeSymbol i) m x := by
  refine PiLp.ext fun a => lp.ext (funext fun j => ?_)
  change TorusGradient.derivative i m (x a) j = (m:ℝ) * (conv (derivativeSymbol i) m x a j)
  rw [component (derivativeSym i),TorusGradient.derivativeCoeff,
    TorusGradient.component,TorusModes.symbol,ite_eq_right hm.ne',derivativeValue]
  simp only [PiLp.smul_apply,smul_eq_mul,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.I_re,Complex.I_im]
  field_simp
  ring

theorem filterCommutator {m : ℕ} (hm : 0 < m) {A : SpatialEnergy.Op G} {L : ℝ}
    (lip : Lipschitz A L) (x : G) :
    ‖smooth m (A x) - A (smooth m x)‖ ≤ moment base * L / m * ‖x‖ := by
  rw [filterIntegral hm,filterIntegral hm]
  exact commutator base hm lip x

theorem derivativeCommutator {m : ℕ} (hm : 0 < m) (i : Fin 3) {A : SpatialEnergy.Op G}
    {L : ℝ} (lip : Lipschitz A L) (x : G) :
    ‖A (TorusGraph.derivative i m x) - TorusGraph.derivative i m (A x)‖ ≤
      moment (derivativeSymbol i) * L * ‖x‖ := by
  rw [derivativeIntegral hm,derivativeIntegral hm,map_smul,← smul_sub,norm_smul,
    Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ m),norm_sub_rev]
  refine (mul_le_mul_of_nonneg_left (commutator _ hm lip x) (by positivity)).trans_eq ?_
  field_simp
end Gravity.TorusKernel
