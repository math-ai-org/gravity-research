module
public import Gravity.ClockAllClocks

/-! The physical pulse and the state evolved with the same operator.
The mean subtracted in the variance is the quantum expectation. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockExperiment
open SpinRows SpinWave SpinFourier ClockBoson ClockPackets ClockSymbol
open Set Filter Topology
open scoped ComplexInnerProductSpace ComplexConjugate
variable {σ ι P : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι]
  [TopologicalSpace P] (W : Device σ ι P) (u : Family σ) (J : ℕ) (t : ℝ) (p : P)

def observable :=
  joint (average W.o (W.n * J)) J W.H (W.C p) (W.G p)

theorem observableSelf : IsSelfAdjoint (observable W J p) := by
  let O := average W.o (W.n * J)
  have o := SpinRows.hermitian W.self (W.n*J)
  have real (f : Test ι) (r : ∀ z, conj (f z) = f z) :
      star ((J:ℝ) • quantize O f) = (J:ℝ) • quantize O f := by
    rw [star_smul,star_trivial, show star (quantize O f) = quantize O f from SpinFourier.hermitian o f r]
  unfold IsSelfAdjoint observable joint
  rw [star_add,real _ (W.realC p),star_smul,star_sub,star_mul,star_mul,real _ W.realH,
    real _ (W.realG p),Complex.star_def,Complex.conj_I,neg_smul,← smul_neg,neg_sub]

def information :=
  let ψ := ClockDecode.evolved W u J t
  let D := observable W J p
  4 / (J:ℝ) * ‖D ψ - ⟪ψ,D ψ⟫ • ψ‖^2

theorem quantum :
    information W u J t p = 4 * signal W u J t p ^ 2 := by
  unfold information signal measured strength
  simp only [horizontalApply,div_pow,Real.sq_sqrt (Nat.cast_nonneg J)]
  unfold observable ClockDecode.evolved
  ring

end Gravity.ClockExperiment
