module
public import Gravity.ClockSymbol

/-! A common integrable majorant for the scaled row commutator. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockSymbol
open SpinFourier SpinWave SpinLimit ClockDuhamel MeasureTheory Complex
open scoped Real FourierTransform

variable {ι E : Type} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open SpinMoments

def size (c : ι → ι → ι → ℝ) := ∑ b, ∑ a, ∑ p, |c p a b|
def scale (w : Space ι) := 1 + radius w
def density (f : Test ι) (w : Space ι) := ‖(𝓕 f) w‖ * scale w ^ 2
def moment (f : Test ι) := ∫ w, density f w
def cost (c : ι → ι → ι → ℝ) (L : ℝ) :=
  3/2 * (size c ^ 2 * L + (size c * L)^2)

theorem sizePos (c : ι → ι → ι → ℝ) : 0 ≤ size c := by unfold size; positivity
theorem scaleOne (w : Space ι) : 1 ≤ scale w := by
  unfold scale radius
  exact le_add_of_nonneg_right (by positivity)

theorem finiteDensity (f : Test ι) : Integrable (density f) := by
  have h := (((SpinMoments.finite f 0).add ((SpinMoments.finite f 1).mul_const 2)).add
    (SpinMoments.finite f 2))
  refine h.congr (Filter.Eventually.of_forall fun w => ?_)
  simp only [Pi.add_apply, density, scale]
  ring

theorem momentEq (f : Test ι) : moment f = mass f 0 + mass f 1 * 2 + mass f 2 := by
  unfold moment mass
  rw [← integral_mul_const, ← integral_add (SpinMoments.finite f 0)
    ((SpinMoments.finite f 1).mul_const 2)]
  refine Eq.trans ?_ (integral_add
    ((SpinMoments.finite f 0).add ((SpinMoments.finite f 1).mul_const 2)) (SpinMoments.finite f 2))
  apply integral_congr_ae
  filter_upwards with w
  simp only [density, scale]
  ring

theorem pairWeight (c : ι → ι → ι → ℝ) {ξ η : ι → ℝ} {X Y : ℝ}
    (hx : ∀ i, |ξ i| ≤ X) (hy : ∀ i, |η i| ≤ Y) :
    weight (pairFreq c ξ η) ≤ X * Y * size c := by
  rw [weight, size, Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [pairFreq, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [coeff, Finset.mul_sum, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [abs_mul, abs_mul, ← mul_assoc, mul_comm |η a|]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (hx p) (hy a) (abs_nonneg _) ((abs_nonneg _).trans (hx p))) (abs_nonneg _)

theorem component (ξ : ι → ℝ) (a : ι) : |ξ a| ≤ weight ξ :=
  Finset.single_le_sum (f := fun i => |ξ i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)

theorem scaleFreq (w : Space ι) (i : ι) : |freq w i| ≤ scale w :=
  (frequency w i).trans (le_add_of_nonneg_left zero_le_one)

theorem polynomial (c : ι → ι → ι → ℝ) {L : ℝ} (hl : 0 ≤ L) (w v : Space ι) :
    let ν := pairFreq c (freq w) (freq v)
    weight (pairFreq c (freq v) ν)*L/2 + weight (pairFreq c (freq w) ν)*L +
      3/2 * (weight ν * L)^2 ≤ scale w ^ 2 * scale v ^ 2 * cost c L := by
  intro ν
  have hw := scaleOne w
  have hv := scaleOne v
  have hc := sizePos c
  have h : weight ν ≤ scale w * scale v * size c := pairWeight c (scaleFreq w) (scaleFreq v)
  have comp (i : ι) := (component ν i).trans h
  have nested (z : Space ι) (hz : scale z ≤ scale w * scale v) :
      weight (pairFreq c (freq z) ν) * L ≤ scale w ^ 2 * scale v ^ 2 * (size c ^ 2 * L) := by
    apply (mul_le_mul_of_nonneg_right (pairWeight c (fun i => (scaleFreq z i).trans hz) comp) hl).trans
    exact le_of_eq (by ring)
  have sq : (weight ν * L)^2 ≤ scale w ^ 2 * scale v ^ 2 * (size c * L)^2 := by
    have hn : 0 ≤ weight ν := by unfold weight; positivity
    apply (pow_le_pow_left₀ (mul_nonneg hn hl) (mul_le_mul_of_nonneg_right h hl) 2).trans
    exact le_of_eq (by ring)
  unfold cost
  linarith [nested v (le_mul_of_one_le_left (zero_le_one.trans hv) hw),
    nested w (le_mul_of_one_le_right (zero_le_one.trans hw) hv)]

end Gravity.ClockSymbol
