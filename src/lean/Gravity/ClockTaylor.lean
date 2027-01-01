module
public import Gravity.ClockCompact
public import Gravity.SpinCopy

/-! Linearization on a state. The remainder depends on ordered pairs of
centered averages applied to that state, not on their operator norms. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockSymbol
open SpinFourier SpinWave SpinLimit ClockDuhamel MeasureTheory Complex
open scoped Real FourierTransform

variable {ι E : Type} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

attribute [local instance] InnerProductSpace.rclikeToReal

def second (O : ι → Op E) (x : ι → ℝ) (v : E) :=
  ∑ i, ∑ j, ‖err O x (err O x v i) j‖

omit [CompleteSpace E] in
theorem square {O : ι → Op E} (x : ι → ℝ) (v : E) (w : Space ι) :
    let A := SpinWave.center O x (freq w)
    ‖A (A v)‖ ≤ SpinMoments.radius w ^ 2 * second O x v := by
  intro A
  have e (u : E) : A u = ∑ i, (↑(freq w i) : ℂ) • I • err O x u i := by
    simp only [Complex.coe_smul, A, centered]
  rw [e v, map_sum, second, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_smul, map_smul, norm_smul, norm_smul, norm_I, one_mul, norm_real, Real.norm_eq_abs,
    e, Finset.mul_sum]
  apply le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (abs_nonneg _))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [norm_smul, norm_smul, norm_I, one_mul, norm_real, Real.norm_eq_abs, ← mul_assoc, pow_two]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (SpinMoments.frequency w i)
    (SpinMoments.frequency w j) (abs_nonneg _) (by unfold SpinMoments.radius; positivity)) (norm_nonneg _)

variable [DecidableEq ι]

def linear (O : ι → Op E) (f : Test ι) (x : ι → ℝ) (v : E) :=
  ∑ i, diff f i (point x) • err O x v i

def firstMode (O : ι → Op E) (f : Test ι) (x : ι → ℝ) (v : E) (w : Space ι) :=
  ∑ i, ((𝓕 (diff f i)) w * scalar x (freq w)) • err O x v i

theorem linearIntegral (O : ι → Op E) (f : Test ι) (x : ι → ℝ) (v : E) :
    Integrable (firstMode O f x v) ∧ (∫ w, firstMode O f x v w) = linear O f x v := by
  refine sumIntegral (F := fun i w => ((𝓕 (diff f i)) w * scalar x (freq w)) • err O x v i)
    (Y := fun i => diff f i (point x) • err O x v i) (fun i => ?_)
  exact ⟨(phaseFinite (diff f i) x).smul_const _, by rw [integral_smul_const, invert]⟩

omit [CompleteSpace E] in
theorem firstModeEq (O : ι → Op E) (f : Test ι) (x : ι → ℝ) (v : E) (w : Space ι) :
    firstMode O f x v w =
      ((𝓕 f) w * scalar x (freq w)) • SpinWave.center O x (freq w) v := by
  rw [firstMode, centered, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fourierDiff, ← Complex.coe_smul, smul_smul, smul_smul]
  congr 1
  ring

theorem taylorMode {O : ι → Op E} (ho : ∀ i, IsSelfAdjoint (O i))
    (f : Test ι) (x : ι → ℝ) (v : E) (w : Space ι) :
    ‖kernel O f w v - ((𝓕 f) w * scalar x (freq w)) • v - firstMode O f x v w‖ ≤
      ‖(𝓕 f) w‖ * SpinMoments.radius w ^ 2 * (second O x v / 2) := by
  rw [firstModeEq, kernel, split]
  change ‖(𝓕 f) w • scalar x (freq w) • flow (SpinWave.center O x (freq w)) 1 v - _ - _‖ ≤ _
  rw [← mul_smul, ← smul_sub, ← smul_sub, norm_smul, norm_mul, scalar, angle,
    norm_exp_ofReal_mul_I, mul_one]
  apply (mul_le_mul_of_nonneg_left ((ClockDuhamel.taylor (skewCenter ho x (freq w)) v).trans
    (div_le_div_of_nonneg_right (square (O := O) x v w) (by norm_num))) (norm_nonneg _)).trans
  exact le_of_eq (by ring)

theorem taylor {O : ι → Op E} (ho : ∀ i, IsSelfAdjoint (O i))
    (f : Test ι) (x : ι → ℝ) (v : E) :
    ‖quantize O f v - f (point x) • v - linear O f x v‖ ≤
      SpinMoments.mass f 2 * (second O x v / 2) := by
  have l := linearIntegral O f x v
  have a := (finite ho f).apply_continuousLinearMap v
  have b := (phaseFinite f x).smul_const v
  have h := (SpinMoments.finite f 2).mul_const (second O x v / 2)
  rw [quantize, ContinuousLinearMap.integral_apply (finite ho f), ← l.2, ← invert f x,
    ← integral_smul_const, ← integral_sub a b, SpinMoments.mass, ← integral_mul_const]
  apply Eq.trans_le _ (norm_integral_le_of_norm_le h
    (Filter.Eventually.of_forall (taylorMode ho f x v)))
  exact congrArg norm (integral_sub (a.sub b) l.1).symm

end Gravity.ClockSymbol
