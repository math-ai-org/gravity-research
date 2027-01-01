module
public import Gravity.SpinSymbol

/-! A single decoding chart and cutoff for a whole family of
observables, independent of the smearing function. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockBall
open Filter Set Topology
open scoped ContDiff
open SpinChart SpinWave SpinFourier SpinRows SpinCopy SpinSymbol Complex
open scoped ComplexInnerProductSpace ComplexConjugate
variable {ι σ : Type} [Fintype σ] [Fintype ι]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}
  (C : Chart V σ n) {o : ι → Op (Row σ)} {K : Set V}

structure Window (C : Chart V σ n) (o : ι → Op (Row σ)) (K : Set V) where
  β : Space ι → ℝ
  D : Space ι → V
  compact : HasCompactSupport β
  smooth : ContDiff ℝ ∞ β
  localD : ∀ y, ContDiffAt ℝ ∞ D y ∨ ∀ᶠ z in 𝓝 y, β z = 0
  correct : ∀ x ∈ K, ∀ᶠ w in 𝓝 (row C x), ⟪C.e,w⟫.im = 0 →
    β (data o w) = 1 ∧ D (data o w) = decode C w

theorem window
    (span : ∀ A : Op (Row σ), IsSelfAdjoint A → A ∈ Submodule.span ℝ (range o))
    (hΨ : ContDiff ℝ ∞ C.Ψ) (hk : IsCompact K)
    (regular : ∀ x ∈ K, ‖encode C x‖ < 1) :
    Nonempty (Window C o K) := by
  obtain ⟨L, col⟩ := column span C.e
  have hL : ContDiff ℝ ∞ L := L.contDiff
  let P := probability C.e L
  let D := fun y => decode C (recover C.e L y)
  let A := fun x => data o (row C x)
  have cp : ContDiff ℝ ∞ P :=
    reCLM.contDiff.comp (((innerSL ℂ C.e).restrictScalars ℝ).contDiff.comp hL)
  have cd (y : Space ι) (hy : 0 < P y) : ContDiffAt ℝ ∞ D y := by
    have recov : ContDiffAt ℝ ∞ (recover C.e L) y :=
      ((cp.contDiffAt.sqrt hy.ne').inv (Real.sqrt_pos.mpr hy).ne').smul hL.contDiffAt
    exact C.R.contDiff.contDiffAt.comp _
      (hΨ.contDiffAt.comp _ (((project C.e).restrictScalars ℝ).contDiff.contDiffAt.comp _ recov))
  have pos (x : V) (hx : x ∈ K) : 0 < ⟪C.e,row C x⟫.re := by
    rw [reference, ofReal_re, Real.sqrt_pos]
    nlinarith [regular x hx, norm_nonneg (encode C x)]
  have sub : A '' K ⊆ {y | 0 < P y} := by
    rintro _ ⟨x,hx,rfl⟩
    exact (onSlice col (pos x hx) (by rw [reference,ofReal_im])).1
  have k := hk.image ((dataContinuous o).comp (rowContinuous C))
  obtain ⟨β,hβ,hc,one,zero⟩ := cutoff k (isOpen_lt continuous_const cp.continuous) sub
  refine ⟨⟨β,D,hc,hβ,fun y => ?_,fun x hx => ?_⟩⟩
  · by_cases b : 0 < P y
    · exact Or.inl (cd y b)
    exact Or.inr (zero y b)
  have pr : Continuous (fun w => ⟪C.e,w⟫.re) :=
    reCLM.continuous.comp (innerSL ℂ C.e).continuous
  filter_upwards [(dataContinuous o).continuousAt.eventually (one _ (mem_image_of_mem A hx)),
    pr.continuousAt.eventually (lt_mem_nhds (pos x hx))] with w eq hw
  exact fun p => ⟨eq,congrArg (decode C) (onSlice col hw p).2⟩

end Gravity.ClockBall
