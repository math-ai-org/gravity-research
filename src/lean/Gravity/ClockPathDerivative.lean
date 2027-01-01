module
public import Gravity.ClockNodes

/-! Time derivatives of the transported row gradients. Fourier inversion
allows differentiation of spatial derivatives without assuming a time
derivative in the Schwartz topology. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockQuadratureTime
open Set Filter Topology MeasureTheory
open Matrix ClockBoson SpinRows SpinWave SpinFourier ClockSymbol ClockPackets
open scoped ComplexConjugate ComplexInnerProductSpace Matrix FourierTransform
variable {σ ι P : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι]
  [TopologicalSpace P]

theorem exchange {F G : ℝ → Test ι} (h : Continuous G)
    (d : ∀ t x, HasDerivAt (fun s => F s x) (G t x) t) (i : ι) (t : ℝ) (x : Space ι) :
    HasDerivAt (fun s => diff (F s) i x) (diff (G t) i x) t := by
  have a : Continuous (fun s => diff (G s) i) :=
    (SchwartzMap.evalCLM ℝ _ _ (axis i) ∘L SchwartzMap.fderivCLM ℝ _ _).continuous.comp h
  have b : Continuous (fun s => (𝓕 (diff (G s) i) : Test ι)) :=
    (SchwartzMap.fourierTransformCLM ℂ).continuous.comp a
  have e (r : ℝ) (y : Space ι) : HasDerivAt (fun s => (𝓕 (diff (F s) i) : Test ι) y)
      ((𝓕 (diff (G r) i) : Test ι) y) r := by
    simp only [fourierDiff]
    exact ((fourierDeriv h d r y).const_mul Complex.I).mul_const _
  simpa only [twice, neg_neg] using fourierDeriv b e t (-x)

variable (W : Device σ ι P)

def timeSymbol (p : P) (t : ℝ) := principal (scaled W.n W.c) W.H (W.F t p)

theorem timeContinuous (p : P) : Continuous (timeSymbol W p) :=
  (continuousPrincipal _ _).comp (W.regular.comp (continuous_id.prodMk continuous_const))

theorem timeDerivative (p : P) (t : ℝ) (x : Space ι) :
    HasDerivAt (fun s => W.F s p x) (timeSymbol W p t x) t := by
  have e : (fun r => W.F r p x) = fun r => W.F t p (W.X (r-t) x) := by
    funext r
    rw [W.pull,W.pull,← W.group,add_sub_cancel]
  have d0 : HasDerivAt (fun r => W.X r x) (velocity (scaled W.n W.c) W.H x) (t-t) := by
    rw [sub_self]
    exact W.velocityAtZero x
  have ds : HasDerivAt (fun r => W.X (r-t) x) (velocity (scaled W.n W.c) W.H x) t := by
    simpa [Function.comp_def] using d0.scomp (h := fun r => r-t) t ((hasDerivAt_id' t).sub_const t)
  have h := ((W.F t p).hasFDerivAt (W.X (t-t) x)).comp_hasDerivAt t ds
  rw [e,timeSymbol,principalApply _ W.H W.realH]
  simpa only [sub_self,W.start,Function.comp_def] using h

def mode (p : P) (t : ℝ) (k : Phase σ) := gradient W.o (W.F t p) k / Real.sqrt W.n
def rate (p : P) (t : ℝ) (k : Phase σ) := gradient W.o (timeSymbol W p t) k / Real.sqrt W.n

theorem modeDerivative (p : P) (k : Phase σ) (t : ℝ) :
    HasDerivAt (fun s => mode W p s k) (rate W p t k) t := by
  unfold mode rate gradient ClockPackets.slope
  apply HasDerivAt.div_const
  apply HasDerivAt.fun_sum
  intro i _
  have h := exchange (F := fun s => W.F s p) (timeContinuous W p) (timeDerivative W p)
    i t (point (centerPoint W.o))
  exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h).mul_const _

theorem rateContinuous (p : P) (k : Phase σ) : Continuous (fun t => rate W p t k) := by
  have s (i : ι) : Continuous (fun t => diff (timeSymbol W p t) i) :=
    (SchwartzMap.evalCLM ℝ _ _ (axis i) ∘L SchwartzMap.fderivCLM ℝ _ _).continuous.comp
      (timeContinuous W p)
  unfold rate gradient
  apply Continuous.div_const
  apply continuous_finsetSum
  intro i _
  exact (Complex.continuous_re.comp
    (((SchwartzMap.toBoundedContinuousFunctionCLM ℝ (Space ι) ℂ).continuous.comp (s i)).eval
      (continuous_const (y := point (centerPoint W.o))))).mul continuous_const

theorem probeMode (p : P) (t : ℝ) (z : Phase σ → ℂ) :
    probe W.o (W.F t p) W.n z = project z (mode W p t) := by
  simp only [probe, project, mode, Finset.sum_div,mul_div_assoc,Complex.ofReal_div]

end Gravity.ClockQuadratureTime
