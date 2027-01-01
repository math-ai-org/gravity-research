module
public import Gravity.ClockChartFlow
public import Gravity.SpinDecode

/-! Coordinates measured with the physical chart's own symbols.
The initial reference row is expressed in an adapted orthonormal basis. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockDecode
open Set Filter Topology ClockBoson SpinRows SpinWave SpinFourier ClockSymbol ClockPackets
open scoped ComplexConjugate ComplexInnerProductSpace
variable {σ P : Type} [Fintype σ] [DecidableEq σ]
  [TopologicalSpace P]
open SpinChart SpinSymbol SpinRealization
variable {τ V : Type} [Fintype τ] [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}
  {C : Chart V τ n} {R : Set V} {H : V → ℝ}
  (D : SpinContinuum.Device C R H) (A : Device σ (Fin D.m) P)

structure Aligned (z : V) : Prop where
  rows : A.n = n
  symbol : A.H = D.f
  law : LieLaw D.o 1 A.c
  start : point (centerPoint A.o) = data D.o (row C z)

def measuredAt (u : Family σ) (J : ℕ) (t : ℝ) (L : V →L[ℝ] ℝ) :=
  ⟪evolved A u J t,quantize (average A.o (A.n*J)) (D.test L) (evolved A u J t)⟫.re

theorem normal {u : Family σ} (hu : prepared A u) :
    ∀ᶠ J in atTop, ∀ t, ‖evolved A u J t‖ = 1 := by
  filter_upwards [hu.1] with J hj t
  exact (isometry (generatorSkew (SpinRows.hermitian A.self _) A.H A.realH _) _ _).trans hj

theorem estimate {T : Slab} {Z : ℝ → V} (sol : Trajectory C R H Z T)
    (regular : ∀ x ∈ R, ‖encode C x‖ < 1) (reg : SmoothNear R H)
    (a : Aligned D A (Z 0)) {u : Family σ} (hu : prepared A u)
    (L : V →L[ℝ] ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ J in atTop, ∀ t ∈ T.closed, |measuredAt D A u J t L - L (Z t)| < ε := by
  filter_upwards [normal D A hu, read A hu T (D.test L) he] with J hj h t ht
  have id : D.test L (path A t) = (L (Z t) : ℂ) := by
    rw [path,a.start,trajectory D A a.rows a.symbol a.law regular reg sol ht]
    exact value C (D.realTest L) (D.out L _ (sol t ht).1)
  let ψ := evolved A u J t
  let B := quantize (average A.o (A.n*J)) (D.test L)
  have eq : measuredAt D A u J t L - L (Z t) = ⟪ψ,B ψ - D.test L (path A t) • ψ⟫.re := by
    rw [inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,id,show ‖ψ‖ = 1 from hj t]
    simp [measuredAt,B,ψ]
  rw [eq]
  apply (Complex.abs_re_le_norm _).trans_lt
  apply (norm_inner_le_norm _ _).trans_lt
  rw [show ‖ψ‖ = 1 from hj t,one_mul]
  exact h t ht

def decode (u : Family σ) (J : ℕ) (t : ℝ) : V :=
  let _ := SpinDecode.finite C
  let b := Module.finBasis ℝ V
  ∑ i, measuredAt D A u J t (b.coord i).toContinuousLinearMap • b i

theorem reconstruct {T : Slab} {Z : ℝ → V} (sol : Trajectory C R H Z T)
    (regular : ∀ x ∈ R, ‖encode C x‖ < 1) (reg : SmoothNear R H)
    (a : Aligned D A (Z 0)) {u : Family σ} (hu : prepared A u)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : V →L[ℝ] E) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ J in atTop, ∀ t ∈ T.closed, ‖L (decode D A u J t) - L (Z t)‖ < ε := by
  let _ := SpinDecode.finite C
  let b := Module.finBasis ℝ V
  let l := fun i => (b.coord i).toContinuousLinearMap
  let k := ∑ i, ‖L (b i)‖
  have hk : 0 ≤ k := Finset.sum_nonneg fun _ _ => norm_nonneg _
  let δ := ε / (k+1)
  have pos : 0 < δ := by unfold δ; positivity
  filter_upwards [eventually_all.mpr (fun i => estimate D A sol regular reg a hu (l i) pos)]
    with J h t ht
  have ex : ∑ i, l i (Z t) • b i = Z t := b.sum_repr _
  have eq : L (decode D A u J t) - L (Z t) =
      ∑ i, (measuredAt D A u J t (l i) - l i (Z t)) • L (b i) := by
    simp_rw [sub_smul,Finset.sum_sub_distrib,← map_smul,← map_sum,ex]
    rfl
  rw [eq]
  have d : δ * (k+1) = ε := div_mul_cancel₀ _ (by positivity)
  apply (norm_sum_le _ _).trans_lt
  apply lt_of_le_of_lt _ (show δ*k < ε by linarith)
  unfold k
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (h i t ht).le (norm_nonneg _)

end Gravity.ClockDecode
