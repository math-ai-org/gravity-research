module
public import Gravity.ClockOrdering

/-! The fixed-cutoff commutator estimate for general Schwartz symbols. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockSymbol
open SpinFourier SpinWave SpinLimit ClockDuhamel MeasureTheory Complex
open scoped Real FourierTransform

variable {ι E : Type} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable [DecidableEq ι]

omit [CompleteSpace E] in
theorem scaledMode {O : ι → Op E} {c : ι → ι → ι → ℝ} {J : ℝ}
    (law : LieLaw O J c) (f g : Test ι) (w v : Space ι) :
    let A := wave O (freq w)
    let B := wave O (freq v)
    I • (J^2 : ℝ) • (kernel O f w * kernel O g v - kernel O g v * kernel O f w) -
        J • leading O c f g (w,v) =
      ((𝓕 f) w * (𝓕 g) v) • I • (J^2 : ℝ) • (flow A 1 * flow B 1 -
        flow B 1 * flow A 1 - flow (A+B) 1 * (A*B-B*A)) := by
  intro A B
  have k : kernel O f w * kernel O g v - kernel O g v * kernel O f w =
      ((𝓕 f) w * (𝓕 g) v) • (flow A 1 * flow B 1 - flow B 1 * flow A 1) := by
    simp only [kernel, flow, one_smul, A, B, smul_mul_assoc, mul_smul_comm, smul_smul,
      mul_comm ((𝓕 g) v), smul_sub]
  rw [k, leadMode, planeAdd, ← rowLie law, mul_smul_comm, smul_comm J (_ * _ : ℂ),
    smul_comm J I, smul_smul J J, ← pow_two, smul_comm (J^2 : ℝ) (_ * _ : ℂ),
    smul_comm I (_ * _ : ℂ), ← smul_sub, ← smul_sub, ← smul_sub]

theorem modeError {O : ι → Op E} {c : ι → ι → ι → ℝ} {J L : ℝ}
    (ho : ∀ i, IsSelfAdjoint (O i)) (law : LieLaw O J c) (op : ∀ i, ‖O i‖ ≤ L)
    (hl : 0 ≤ L) (f g : Test ι) (w v : Space ι) :
    ‖I • (J^2 : ℝ) • (kernel O f w * kernel O g v - kernel O g v * kernel O f w) -
      J • leading O c f g (w,v)‖ ≤ density f w * density g v * cost c L := by
  rw [scaledMode law, norm_smul, norm_mul, norm_smul, norm_I, one_mul, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg J)]
  apply (mul_le_mul_of_nonneg_left ((scaledPair ho law op (freq w) (freq v)).trans
    (polynomial c hl w v)) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans
  unfold density
  exact le_of_eq (by ring)

theorem orderedError {O : ι → Op E} {c : ι → ι → ι → ℝ} {J L : ℝ}
    (ho : ∀ i, IsSelfAdjoint (O i)) (law : LieLaw O J c) (op : ∀ i, ‖O i‖ ≤ L)
    (hl : 0 ≤ L) (f g : Test ι) :
    ‖I • (J^2 : ℝ) • (quantize O f * quantize O g - quantize O g * quantize O f) -
      J • ordered O c f g‖ ≤ moment f * moment g * cost c L := by
  have h := commIntegral ho f g
  have r := leadIntegral ho c f g
  have hi := ((finiteDensity f).mul_prod (finiteDensity g)).mul_const (cost c L)
  rw [← h.2, ← r.2, ← integral_smul, ← integral_smul, ← integral_smul]
  refine Eq.trans_le ?_ ((norm_integral_le_of_norm_le hi (Filter.Eventually.of_forall
    (fun z => modeError ho law op hl f g z.1 z.2))).trans ?_)
  · exact congrArg norm (integral_sub ((h.1.smul (J^2 : ℝ)).smul I) (r.1.smul J)).symm
  · rw [integral_mul_const, integral_prod_mul]
    exact le_rfl

def errorCost (c : ι → ι → ι → ℝ) (L : ℝ) (f g : Test ι) :=
  moment f * moment g * cost c L + orderCost c L f g

/-- The bound contains no representation dimension or replica number.
In particular no assumption identifies a commutator limit with a classical bracket. -/
theorem commutator {O : ι → Op E} {c : ι → ι → ι → ℝ} {J L : ℝ}
    (ho : ∀ i, IsSelfAdjoint (O i)) (law : LieLaw O J c) (op : ∀ i, ‖O i‖ ≤ L)
    (hj : 0 < J) (hl : 0 ≤ L) (f g : Test ι) :
    ‖I • ((J • quantize O f) * (J • quantize O g) -
      (J • quantize O g) * (J • quantize O f)) - J • quantize O (principal c f g)‖ ≤
        errorCost c L f g := by
  simp only [smul_mul_assoc, mul_smul_comm, ← smul_sub, smul_smul, ← pow_two]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (J • ordered O c f g) _).trans
    (add_le_add (orderedError ho law op hl f g) (ordering ho law op hj f g))

end Gravity.ClockSymbol
