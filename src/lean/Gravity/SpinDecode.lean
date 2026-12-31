module
public import Gravity.SpinContinuum

/-! A single copy count suffices for all coordinates at fixed resolution.
There is no bound on the coordinate cost uniform in the cutoff. -/
noncomputable section
@[expose] public section
namespace Gravity.SpinDecode
open SpinWave SpinFourier SpinRows SpinCopy SpinChart SpinRealization SpinContinuum Filter
open scoped ComplexInnerProductSpace ContDiff Topology

variable {σ V E : Type} [Fintype σ] [Nonempty σ] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {C : Chart V σ n}
  {K : Set V} {H : V → ℝ}

def Observables (D : Device C K H) :=
  (∀ J : ℕ, IsSelfAdjoint ((J : ℝ) • quantize (average D.o (n*J)) D.f)) ∧
  ∀ G : V → ℝ, SmoothNear K G → ∃ g : Test (Fin D.m),
    (∀ J : ℕ, IsSelfAdjoint (quantize (average D.o (n*J)) g)) ∧
    ∀ T : ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ J : ℕ in atTop, ∀ Z, Trajectory C K H Z T →
      ∀ t, |t| ≤ T → experiment C D.o J D.f g Z G t < ε

theorem observables (D : Device C K H) (hn : 0 < n) (hΨ : ContDiff ℝ ∞ C.Ψ)
    (hk : IsCompact K) (regular : ∀ x ∈ K, ‖encode C x‖ < 1)
    (smooth : SmoothNear K H) : Observables D :=
  forSymbol C D.ho D.span hn hΨ hk regular smooth D.f D.hf D.rep

omit [Nonempty σ] in
theorem finite (C : Chart V σ n) : FiniteDimensional ℝ V := by
  let : FiniteDimensional ℝ (Row σ) := FiniteDimensional.trans ℝ ℂ _
  exact FiniteDimensional.of_injective C.T.toLinearMap
    (Function.LeftInverse.injective (g := C.R) C.retract)

def read (D : Device C K H) (J : ℕ) (x : V) (t : ℝ) (L : V →L[ℝ] ℝ) :=
  expect (quantize (average D.o (n*J)) (D.test L)) (state D.o n J D.f (row C x) t)

def decode (D : Device C K H) (J : ℕ) (x : V) (t : ℝ) : V :=
  let _ := finite C
  let b := Module.finBasis ℝ V
  ∑ i, read D J x t (b.coord i).toContinuousLinearMap • b i

theorem readError (D : Device C K H)
    (regular : ∀ x ∈ K, ‖encode C x‖ < 1) {T : ℝ} {Z : ℝ → V}
    (path : Trajectory C K H Z T) (J : ℕ) (A : V →L[ℝ] ℝ) {t : ℝ} (ht : |t| ≤ T) :
    |read D J (Z 0) t A - A (Z t)| ≤ discrepancy D J Z A (A (Z t)) t := by
  let ψ := state D.o n J D.f (row C (Z 0)) t
  let B := quantize (average D.o (n*J)) (D.test A)
  have unit : ‖ψ‖ = 1 := (isometry
    (generatorSkew (SpinRows.hermitian D.ho _) D.f D.hf _) _ _).trans
      (normalized (chartUnit C (regular _ (path 0 (by rw [abs_zero]; exact (abs_nonneg _).trans ht)).1)) _)
  have eq : read D J (Z 0) t A - A (Z t) = ⟪ψ, B ψ - (A (Z t) : ℂ) • ψ⟫.re := by
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, unit]
    simp [read,expect,B,ψ]
  rw [eq]
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  rw [unit,one_mul,Complex.coe_smul]
  exact le_rfl

theorem coordinate (D : Device C K H) (hn : 0 < n)
    (regular : ∀ x ∈ K, ‖encode C x‖ < 1) (smooth : SmoothNear K H)
    {T : ℝ} {Z : ℝ → V} (path : Trajectory C K H Z T) (L : V →L[ℝ] ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J : ℕ in atTop, ∀ t, |t| ≤ T → |read D J (Z 0) t L - L (Z t)| < ε := by
  filter_upwards [compare D hn regular smooth path L hε] with J hJ
  intro t ht
  have e := hJ t ht (L (Z t))
  rw [sub_self, abs_zero, add_zero] at e
  exact (readError D regular path J L ht).trans_lt e

theorem reconstruct (D : Device C K H) (hn : 0 < n)
    (regular : ∀ x ∈ K, ‖encode C x‖ < 1) (smooth : SmoothNear K H)
    {T : ℝ} {Z : ℝ → V} (path : Trajectory C K H Z T) (I : V →L[ℝ] E)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J : ℕ in atTop, ∀ t, |t| ≤ T → ‖I (decode D J (Z 0) t) - I (Z t)‖ < ε := by
  let _ := finite C
  let b := Module.finBasis ℝ V
  let L := fun i => (b.coord i).toContinuousLinearMap
  let k := ∑ i, ‖I (b i)‖
  have hk : 0 ≤ k := Finset.sum_nonneg fun _ _ => norm_nonneg _
  let δ := ε / (k+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have all := eventually_all.mpr (fun i => coordinate D hn regular smooth path (L i) hδ)
  filter_upwards [all] with J hj
  intro t ht
  have expand : ∑ i, L i (Z t) • b i = Z t := b.sum_repr _
  have eq : I (decode D J (Z 0) t) - I (Z t) =
      ∑ i, (read D J (Z 0) t (L i) - L i (Z t)) • I (b i) := by
    simp_rw [sub_smul, Finset.sum_sub_distrib, ← map_smul, ← map_sum, expand]
    rfl
  rw [eq]
  refine (norm_sum_le _ _).trans_lt ?_
  have bound : δ * k < ε := by
    have h : δ * (k+1) = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  apply lt_of_le_of_lt _ bound
  unfold k
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hj i t ht).le (norm_nonneg _)

end Gravity.SpinDecode
