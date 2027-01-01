module
public import Gravity.ClockFlow

/-! Operator transport on a signed time interval. Both the quantum unitary
and the classical velocity use the same row Hamiltonian. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockSymbol
open SpinFourier SpinWave SpinLimit ClockDuhamel MeasureTheory Complex
open scoped Real FourierTransform

variable {ι E : Type} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open scoped ComplexConjugate

theorem reverse (D : Op E) (s : ℝ) :
    HasDerivAt (fun r => flow D (-r)) (-(flow D (-s)*D)) s := by
  simpa only [zero_sub] using back D 0 s

theorem transportDerivative (D : Op E) {B : ℝ → Op E} {t s : ℝ} {V : Op E}
    (d : HasDerivAt B V (t-s)) :
    HasDerivAt (fun r => flow D (-r) * B (t-r) * flow D r)
      (flow D (-s) * (B (t-s)*D - D*B (t-s) - V) * flow D s) s := by
  have h := ((reverse D s).mul
    (d.scomp (h := fun r => t-r) s ((hasDerivAt_id' s).const_sub t))).mul (left D s)
  convert h using 1 <;> try rfl
  simp only [Pi.mul_apply, Function.comp_apply, neg_smul, one_smul]
  noncomm_ring

theorem transportBound {D : Op E} (hd : star D = -D) {B V : ℝ → Op E}
    (d : ∀ r, HasDerivAt B (V r) r) {t C : ℝ}
    (bound : ∀ r, |r| ≤ |t| → ‖B r*D - D*B r - V r‖ ≤ C) :
    ‖flow D (-t) * B 0 * flow D t - B t‖ ≤ |t| * C := by
  let W (s : ℝ) := flow D (-s) * B (t-s) * flow D s
  let R (s : ℝ) := B (t-s)*D - D*B (t-s) - V (t-s)
  have dw (s : ℝ) : HasDerivAt W (flow D (-s) * R s * flow D s) s :=
    transportDerivative D (d (t-s))
  have dp (s : ℝ) : HasDerivAt (fun r => W (t*r))
      (t • (flow D (-(t*s)) * R (t*s) * flow D (t*s))) s := by
    simpa [Function.comp_def] using (dw (t*s)).scomp (h := fun r => t*r) s
      ((hasDerivAt_id' s).const_mul t)
  have est (s : ℝ) (hs : s ∈ Set.Ico (0:ℝ) 1) :
      ‖t • (flow D (-(t*s)) * R (t*s) * flow D (t*s))‖ ≤ |t| * C := by
    rw [norm_smul, Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply (sandwich (contract hd _) (contract hd _) (R (t*s))).trans
    apply bound
    rw [← mul_one_sub, abs_mul, abs_of_nonneg (sub_nonneg.mpr hs.2.le)]
    exact mul_le_of_le_one_right (abs_nonneg _) (sub_le_self _ hs.1)
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun s _ => (dp s).hasDerivWithinAt) est
  simpa [W, show flow D 0 = 1 by simp [flow]] using h

variable [DecidableEq ι]

theorem heisenberg {O : ι → Op E} {c : ι → ι → ι → ℝ} {J L : ℝ}
    (ho : ∀ i, IsSelfAdjoint (O i)) (law : LieLaw O J c) (op : ∀ i, ‖O i‖ ≤ L)
    (hj : 0 < J) (hl : 0 ≤ L) (f g : Test ι) :
    let B := J • quantize O g
    let D := generator O f J
    ‖B*D - D*B - J • quantize O (principal c f g)‖ ≤ errorCost c L f g := by
  intro B D
  have id : B*D - D*B =
      I • ((J • quantize O f) * B - B * (J • quantize O f)) := by
    rw [show D = -(I • J • quantize O f) from rfl, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc,
      smul_sub]
    abel
  rw [id]
  exact commutator ho law op hj hl f g

theorem adjointFlow {D : Op E} (hd : star D = -D) (t : ℝ) :
    star (flow D t) = flow D (-t) := by
  rw [flow, NormedSpace.star_exp, star_smul, star_trivial, hd, smul_neg, flow, neg_smul]

theorem egorov {O : ι → Op E} {c : ι → ι → ι → ℝ} {J L : ℝ}
    (ho : ∀ i, IsSelfAdjoint (O i)) (law : LieLaw O J c) (op : ∀ i, ‖O i‖ ≤ L)
    (hj : 0 < J) (hl : 0 ≤ L) {f : Test ι} (hf : ∀ y, conj (f y) = f y)
    (X : ℝ → Space ι → Space ι) (start : ∀ x, X 0 x = x)
    (group : ∀ t s x, X (t+s) x = X t (X s x))
    (d : ∀ x, HasDerivAt (fun s => X s x) (velocity c f x) 0)
    {F : ℝ → Test ι} (reg : Continuous F) (pull : ∀ t x, F t x = F 0 (X t x))
    {t C : ℝ} (bound : ∀ r, |r| ≤ |t| → errorCost c L f (F r) ≤ C) :
    let U := flow (generator O f J) t
    ‖star U * (J • quantize O (F 0)) * U - J • quantize O (F t)‖ ≤ |t| * C := by
  intro U
  have hd := generatorSkew ho f hf J
  rw [show star U = _ from adjointFlow hd t]
  exact transportBound hd (t := t) (B := fun r => J • quantize O (F r))
    (V := fun r => J • quantize O (principal c f (F r)))
    (fun r => (pullback ho hf X start group d reg pull r).const_smul J)
    (fun r hr => (heisenberg ho law op hj hl f (F r)).trans (bound r hr))

end Gravity.ClockSymbol
