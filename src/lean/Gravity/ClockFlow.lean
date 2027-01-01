module
public import Gravity.ClockDifferentiate

/-! Transport by the row vector field in the spin dynamics. The sign of
the symbol is fixed by differentiating a transported observable at time zero. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockSymbol
open SpinFourier SpinWave SpinLimit ClockDuhamel MeasureTheory Complex
open scoped Real FourierTransform

variable {ι E : Type} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open scoped ComplexConjugate
variable [DecidableEq ι]

theorem expansion (x : Space ι) : x = ∑ i, x i • axis i := by
  ext a
  change (EuclideanSpace.proj a) x = (EuclideanSpace.proj a) _
  rw [map_sum]
  simp [axis]

theorem differential (f : Test ι) (x v : Space ι) :
    fderiv ℝ f x v = ∑ a, v a • diff f a x := by
  conv_lhs => rw [expansion v]
  simp only [map_sum, map_smul, diffApply]

omit [DecidableEq ι] in
def velocity (c : ι → ι → ι → ℝ) (f : Test ι) (x : Space ι) :=
  point (field f c (fun i => x i))

theorem velocityApply (c : ι → ι → ι → ℝ) (f : Test ι) (hf : ∀ y, conj (f y) = f y)
    (x : Space ι) (a : ι) :
    (velocity c f x a : ℂ) = ∑ p, (∑ b, c p a b * x b) • diff f p x := by
  change ((fderiv ℝ f x (direction c (fun i => x i) a)).re : ℂ) = _
  rw [realDerivative f hf, differential]
  rfl

theorem principalApply (c : ι → ι → ι → ℝ) (f : Test ι) (hf : ∀ y, conj (f y) = f y)
    (g : Test ι) (x : Space ι) :
    principal c f g x = fderiv ℝ g x (velocity c f x) := by
  rw [differential]
  simp only [principal, sum_apply, smul_apply, coordApply, bracketTerm, times,
    SchwartzMap.pairing_apply_apply, ContinuousLinearMap.mul_apply']
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm, ← Complex.coe_smul (velocity c f x a), smul_eq_mul, velocityApply c f hf,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_smul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ => by rw [mul_smul, smul_mul_assoc, smul_mul_assoc]

theorem continuousPrincipal (c : ι → ι → ι → ℝ) (f : Test ι) :
    Continuous (principal c f) := by
  have hd (a : ι) : Continuous (fun g : Test ι => diff g a) :=
    (SchwartzMap.evalCLM ℝ _ _ (axis a) ∘L SchwartzMap.fderivCLM ℝ _ _).continuous
  unfold principal
  refine continuous_finsetSum _ fun b _ => continuous_finsetSum _ fun a _ =>
    continuous_finsetSum _ fun p _ => Continuous.smul (f := fun _ : Test ι => c p a b) (g := fun g : Test ι =>
      coord b (bracketTerm f g p a)) continuous_const ?_
  exact (SchwartzMap.smulLeftCLM ℂ (inner ℝ · (axis b))).continuous.comp
    (((SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ)) (diff f p)).continuous.comp (hd a))

/-- Only the initial velocity, flow law and regularity of the classical
pullback enter here. No evolution equation for quantized observables is assumed. -/
theorem pullback {O : ι → Op E} (ho : ∀ i, IsSelfAdjoint (O i))
    {c : ι → ι → ι → ℝ} {f : Test ι} (hf : ∀ y, conj (f y) = f y)
    (X : ℝ → Space ι → Space ι) (start : ∀ x, X 0 x = x)
    (group : ∀ t s x, X (t+s) x = X t (X s x))
    (d : ∀ x, HasDerivAt (fun s => X s x) (velocity c f x) 0)
    {F : ℝ → Test ι} (reg : Continuous F) (pull : ∀ t x, F t x = F 0 (X t x)) (t : ℝ) :
    HasDerivAt (fun s => quantize O (F s)) (quantize O (principal c f (F t))) t := by
  refine quantizeDeriv ho ((continuousPrincipal c f).comp reg) (fun s x => ?_) t
  have e : (fun r => F r x) = fun r => F s (X (r-s) x) := by
    ext1 r
    rw [pull r, pull s, ← group, add_sub_cancel]
  have ds : HasDerivAt (fun r => X (r-s) x) (velocity c f x) s := by
    have d0 : HasDerivAt (fun r => X r x) (velocity c f x) (s-s) := by rw [sub_self]; exact d x
    simpa [Function.comp_def] using d0.scomp (h := fun r => r-s) s ((hasDerivAt_id' s).sub_const s)
  have h := ((F s).hasFDerivAt (X (s-s) x)).comp_hasDerivAt s ds
  rw [e, Function.comp_apply, principalApply c f hf]
  simpa only [sub_self, start, Function.comp_def] using h

end Gravity.ClockSymbol
