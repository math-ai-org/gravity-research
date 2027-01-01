module
public import Gravity.ClockEgorov

/-! Uniformity for compact parameter sets at a fixed cutoff. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockSymbol
open SpinFourier SpinWave SpinLimit ClockDuhamel MeasureTheory Complex
open scoped Real FourierTransform

variable {ι E : Type} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open Filter Topology Set
open scoped ComplexConjugate
variable {P : Type} [TopologicalSpace P] [FirstCountableTopology P]

theorem massContinuous {F : P → Test ι} (reg : Continuous F) (k : ℕ) :
    Continuous (fun p => SpinMoments.mass (F p) k) := by
  have hc : Continuous (fun p => (𝓕 (F p) : Test ι)) :=
    (SchwartzMap.fourierTransformCLM ℂ).continuous.comp reg
  apply continuous_iff_continuousAt.mpr
  intro p
  obtain ⟨b,hb,near⟩ := weightedMajorant k (hc.continuousAt (x := p))
  let r := (2 * π)^k
  refine tendsto_integral_filter_of_dominated_convergence (l := 𝓝 p)
    (f := fun w => ‖(𝓕 (F p)) w‖ * SpinMoments.radius w ^ k)
    (F := fun p w => ‖(𝓕 (F p)) w‖ * SpinMoments.radius w ^ k) (fun w => r*b w)
    (Eventually.of_forall fun p => (SpinMoments.finite (F p) k).aestronglyMeasurable)
    ?_ (hb.const_mul r) ?_
  · filter_upwards [near] with q h
    filter_upwards with w
    apply le_trans _ (mul_le_mul_of_nonneg_left (h w) (show 0 ≤ r by unfold r; positivity))
    unfold SpinMoments.radius r
    rw [Real.norm_of_nonneg (by positivity), mul_pow]
    exact le_of_eq (by ring)
  · filter_upwards with w
    have h : Continuous (fun p => (𝓕 (F p) : Test ι) w) :=
      ((SchwartzMap.toBoundedContinuousFunctionCLM ℝ (Space ι) ℂ).continuous.comp hc).eval
        continuous_const
    exact (h.norm.mul continuous_const).continuousAt

theorem momentContinuous {F : P → Test ι} (reg : Continuous F) :
    Continuous (fun p => ClockSymbol.moment (F p)) := by
  simp_rw [momentEq]
  exact ((massContinuous reg 0).add ((massContinuous reg 1).mul continuous_const)).add
    (massContinuous reg 2)

variable [DecidableEq ι]

omit [FirstCountableTopology P] in
theorem bracketTermContinuous {F : P → Test ι} (reg : Continuous F)
    (f : Test ι) (i j : ι) :
    Continuous (fun p => bracketTerm f (F p) i j) :=
  ((SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ)) (diff f i)).continuous.comp
    (((SchwartzMap.evalCLM ℝ _ _ (axis j) ∘L SchwartzMap.fderivCLM ℝ _ _).continuous).comp reg)

theorem errorContinuous {F : P → Test ι} (reg : Continuous F)
    (c : ι → ι → ι → ℝ) (L : ℝ) (f : Test ι) :
    Continuous (fun p => errorCost c L f (F p)) := by
  unfold errorCost orderCost coordCost
  apply Continuous.add
  · exact (continuous_const.mul (momentContinuous reg)).mul continuous_const
  refine continuous_finsetSum _ fun b _ => continuous_finsetSum _ fun a _ =>
    continuous_finsetSum _ fun i _ => ?_
  exact continuous_const.mul (((massContinuous (bracketTermContinuous reg f i a) 1).mul
    continuous_const).div_const _)

theorem uniformCost {K : Set P} (hk : IsCompact K) {F : ℝ → P → Test ι}
    (reg : Continuous (Function.uncurry F)) (c : ι → ι → ι → ℝ) (L T : ℝ) (f : Test ι) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, |t| ≤ T → ∀ p ∈ K, errorCost c L f (F t p) ≤ C := by
  have h := (isCompact_Icc (a := -T) (b := T)).prod hk
  obtain ⟨B,hB⟩ := (h.image (errorContinuous reg c L f)).bddAbove
  exact ⟨max 0 B, le_max_left _ _, fun t ht p hp =>
    (hB ⟨(t,p), ⟨abs_le.mp ht,hp⟩,rfl⟩).trans (le_max_right _ _)⟩

/-- One transport constant for every replica count, time and test on the
specified compact set. The row representation can vary with the replica count. -/
theorem uniformTransport {K : Set P} (hk : IsCompact K) {F : ℝ → P → Test ι}
    (reg : Continuous (Function.uncurry F)) {c : ι → ι → ι → ℝ}
    {f : Test ι} (hf : ∀ y, conj (f y) = f y)
    (X : ℝ → Space ι → Space ι) (start : ∀ x, X 0 x = x)
    (group : ∀ t s x, X (t+s) x = X t (X s x))
    (d : ∀ x, HasDerivAt (fun s => X s x) (velocity c f x) 0)
    (pull : ∀ t p x, F t p x = F 0 p (X t x)) (L T : ℝ) (hl : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] (O : ι → Op H) (J : ℝ), (∀ i, IsSelfAdjoint (O i)) →
      LieLaw O J c → (∀ i, ‖O i‖ ≤ L) → 0 < J → ∀ t, |t| ≤ T → ∀ p ∈ K,
      let U := flow (generator O f J) t
      ‖star U * (J • quantize O (F 0 p)) * U - J • quantize O (F t p)‖ ≤ C := by
  obtain ⟨B,hB,h⟩ := uniformCost hk reg c L T f
  refine ⟨|T| * B, by positivity, ?_⟩
  intro H _ _ _ O J ho law op hj t ht p hp
  have hr : Continuous (fun r => F r p) := reg.comp (continuous_id.prodMk continuous_const)
  exact (egorov ho law op hj hl hf X start group d hr (fun s => pull s p)
    (t := t) (C := B) (fun r hr => h r (hr.trans ht) p hp)).trans
    (mul_le_mul_of_nonneg_right (ht.trans (le_abs_self T)) hB)

end Gravity.ClockSymbol
