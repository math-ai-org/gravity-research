module
public import Gravity.ClockCharacteristic

/-! The forward coordinate map is smooth wherever the reference
amplitude is positive. Only smoothness of the inverse chart is input. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockLie
open SpinRows SpinWave SpinFourier ClockSymbol SpinSymbol ClockBoson
open Set Filter Topology
open scoped ComplexConjugate ComplexInnerProductSpace
variable {ι τ : Type} [Fintype ι] [Fintype τ] {c : ι → ι → ι → ℝ}
open SpinChart SpinRealization
open scoped ContDiff
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}
  (C : Chart V τ n) {o : ι → Op (Row τ)} {z : V}

theorem inverse (reg : ContDiff ℝ ∞ C.Ψ) : ContDiff ℝ ∞ C.Φ := by
  let e : Row τ ≃ₜ Row τ :=
    ⟨⟨C.Ψ,C.Φ,C.right,C.left⟩,C.inverseSmooth.continuous,C.smooth.continuous⟩
  have l (a : Row τ) :
      (fderiv ℝ C.Ψ a).comp (fderiv ℝ C.Φ (C.Ψ a)) = ContinuousLinearMap.id ℝ _ := by
    have u := (C.inverseSmooth (C.Φ (C.Ψ a))).hasFDerivAt.comp (C.Ψ a)
      (C.smooth _).hasFDerivAt
    rw [C.right,show C.Ψ ∘ C.Φ = id from funext C.left] at u
    exact u.unique (hasFDerivAt_id _)
  have r (a : Row τ) :
      (fderiv ℝ C.Φ (C.Ψ a)).comp (fderiv ℝ C.Ψ a) = ContinuousLinearMap.id ℝ _ := by
    have u := (C.smooth (C.Ψ a)).hasFDerivAt.comp a (C.inverseSmooth a).hasFDerivAt
    rw [show C.Φ ∘ C.Ψ = id from funext C.right] at u
    exact u.unique (hasFDerivAt_id _)
  let jac := fun a => ContinuousLinearEquiv.ofContinuousLinearMap
    (fderiv ℝ C.Ψ a) (fderiv ℝ C.Φ (C.Ψ a)) (l a) (r a)
  exact e.contDiff_symm (f₀' := jac) (fun a => (C.inverseSmooth a).hasFDerivAt) reg

def embed (o : ι → Op (Row τ)) (x : V) := data o (row C x)

theorem smoothAt (o : ι → Op (Row τ)) (reg : ContDiff ℝ ∞ C.Ψ)
    (inside : ‖encode C z‖ < 1) : ContDiffAt ℝ 2 (embed C o) z := by
  have u : ContDiff ℝ 2 (data o) := (contDiff_piLp 2).mpr fun i =>
    Complex.reCLM.contDiff.comp (ContDiff.inner ℂ contDiff_id ((o i).restrictScalars ℝ).contDiff)
  have a : ContDiffAt ℝ 2 (encode C) z :=
    ((inverse C reg).of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).contDiffAt.comp z C.T.contDiff.contDiffAt
  have p : 1 - ‖encode C z‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg (encode C z)]
  have h : ContDiffAt ℝ 2 (row C) z :=
    ((((contDiffAt_const (c := (1:ℝ))).sub (a.norm_sq ℂ)).sqrt p).smul contDiffAt_const).add a
  exact u.contDiffAt.comp z h

theorem regularNear {H : V → ℝ} {f : Test ι} (rep : Represents C o f H z) :
    ∀ᶠ x in 𝓝 z, Represents C o f H x :=
  (rowContinuous C).continuousAt.eventually (eventually_eventually_nhds.mpr rep)

theorem symbolOn {H : V → ℝ} {f : Test ι} (rep : Represents C o f H z) :
    val f ∘ embed C o =ᶠ[𝓝 z] H := by
  filter_upwards [regularNear C rep] with x h
  have e := h.self_of_nhds (by rw [SpinChart.reference,Complex.ofReal_im])
  rw [recovered] at e
  exact e

end Gravity.ClockLie
