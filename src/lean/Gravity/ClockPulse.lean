module
public import Gravity.ClockTaylor

/-! The two parts of the joint pulse in Appendix J.4. The normal pulse
is a commutator with the generator of the time evolution. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockSymbol
open SpinFourier SpinWave SpinLimit ClockDuhamel MeasureTheory Complex
open scoped Real FourierTransform

variable {ι E : Type} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open scoped ComplexConjugate

def joint (O : ι → Op E) (J : ℝ) (H C G : Test ι) :=
  J • quantize O C + I • ((J • quantize O G) * (J • quantize O H) -
    (J • quantize O H) * (J • quantize O G))

def evolved (O : ι → Op E) (J : ℝ) (H C G : Test ι) (t : ℝ) :=
  let U := flow (generator O H J) t
  star U * joint O J H C G * U

theorem quantizeAdd {O : ι → Op E} (ho : ∀ i, IsSelfAdjoint (O i)) (f g : Test ι) :
    quantize O (f+g) = quantize O f + quantize O g := by
  have h (w : Space ι) : kernel O (f+g) w = kernel O f w + kernel O g w := by
    simp [kernel, FourierTransform.fourier_add, add_smul]
  unfold quantize
  simp_rw [h]
  exact integral_add (finite ho f) (finite ho g)

variable [DecidableEq ι]

def jointSymbol (c : ι → ι → ι → ℝ) (H C G : Test ι) := C + principal c G H

theorem initial {O : ι → Op E} {c : ι → ι → ι → ℝ} {J L : ℝ}
    (ho : ∀ i, IsSelfAdjoint (O i)) (law : LieLaw O J c) (op : ∀ i, ‖O i‖ ≤ L)
    (hj : 0 < J) (hl : 0 ≤ L) (H C G : Test ι) :
    ‖joint O J H C G - J • quantize O (jointSymbol c H C G)‖ ≤ errorCost c L G H := by
  rw [joint, jointSymbol, quantizeAdd ho, smul_add, add_sub_add_left_eq_sub]
  exact commutator ho law op hj hl G H

theorem evolvedBound {O : ι → Op E} {c : ι → ι → ι → ℝ} {J L : ℝ}
    (ho : ∀ i, IsSelfAdjoint (O i)) (law : LieLaw O J c) (op : ∀ i, ‖O i‖ ≤ L)
    (hj : 0 < J) (hl : 0 ≤ L) {H : Test ι} (hf : ∀ y, conj (H y) = H y)
    (C G F : Test ι) (t : ℝ) {B : ℝ}
    (tr : let U := flow (generator O H J) t
          ‖star U * (J • quantize O (jointSymbol c H C G)) * U - J • quantize O F‖ ≤ B) :
    ‖evolved O J H C G t - J • quantize O F‖ ≤ errorCost c L G H + B := by
  let U := flow (generator O H J) t
  have h := generatorSkew ho H hf J
  have b : ‖U‖ ≤ 1 := contract h t
  have a : ‖star U‖ ≤ 1 := by rw [show star U = _ from adjointFlow h t]; exact contract h _
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (star U * (J • quantize O (jointSymbol c H C G)) * U) _).trans (add_le_add ?_ tr)
  change ‖star U * joint O J H C G * U - _‖ ≤ _
  rw [← sub_mul, ← mul_sub]
  exact (sandwich a b _).trans (initial ho law op hj hl H C G)

theorem approximate {O : ι → Op E} (ho : ∀ i, IsSelfAdjoint (O i))
    (F : Test ι) {J R : ℝ} (hj : 0 < J) {A : Op E} (h : ‖A - J • quantize O F‖ ≤ R)
    (x : ι → ℝ) (v : E) (unit : ‖v‖ = 1) :
    ‖A v - J • F (point x) • v - J • linear O F x v‖ ≤
      R + SpinMoments.mass F 2 * (J * second O x v) / 2 := by
  have d := (A - J • quantize O F).le_of_opNorm_le h v
  rw [unit, mul_one] at d
  have eq : A v - J • F (point x) • v - J • linear O F x v =
      (A - J • quantize O F) v + J • (quantize O F v - F (point x) • v - linear O F x v) := by
    simp only [sub_apply, smul_apply, smul_sub]
    abel
  rw [eq]
  refine (norm_add_le _ _).trans (add_le_add d ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hj]
  exact (mul_le_mul_of_nonneg_left (ClockSymbol.taylor ho F x v) hj.le).trans (le_of_eq (by ring))

theorem pulseError {O : ι → Op E} {c : ι → ι → ι → ℝ} {J L : ℝ}
    (ho : ∀ i, IsSelfAdjoint (O i)) (law : LieLaw O J c) (op : ∀ i, ‖O i‖ ≤ L)
    (hj : 0 < J) (hl : 0 ≤ L) {H : Test ι} (hf : ∀ y, conj (H y) = H y)
    (C G : Test ι) (X : ℝ → Space ι → Space ι) (start : ∀ x, X 0 x = x)
    (group : ∀ t s x, X (t+s) x = X t (X s x))
    (d : ∀ x, HasDerivAt (fun s => X s x) (velocity c H x) 0)
    {F : ℝ → Test ι} (reg : Continuous F)
    (pull : ∀ t x, F t x = jointSymbol c H C G (X t x))
    {t B : ℝ} (bound : ∀ r, |r| ≤ |t| → errorCost c L H (F r) ≤ B)
    (x : ι → ℝ) (v : E) (unit : ‖v‖ = 1) :
    ‖evolved O J H C G t v - J • F t (point x) • v - J • linear O (F t) x v‖ ≤
      errorCost c L G H + |t| * B + SpinMoments.mass (F t) 2 * (J * second O x v) / 2 := by
  have init : F 0 = jointSymbol c H C G := by ext1 y; rw [pull, start]
  have h := egorov ho law op hj hl hf X start group d reg
    (fun s y => by rw [init, pull]) bound
  rw [init] at h
  exact approximate ho _ hj (evolvedBound ho law op hj hl hf C G _ t h) x v unit

end Gravity.ClockSymbol
