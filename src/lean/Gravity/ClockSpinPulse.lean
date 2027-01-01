module
public import Gravity.ClockVariance

/-! Fixed-cutoff estimate on the physical nJ-row state. The constant is
chosen before the replica number, time, test and state. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockSymbol
open SpinFourier SpinWave SpinLimit ClockDuhamel MeasureTheory Complex
open scoped Real FourierTransform

variable {ι E : Type} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open SpinRows Set
open scoped ComplexConjugate
variable [DecidableEq ι] {P : Type} [TopologicalSpace P] [FirstCountableTopology P]

theorem leftContinuous {G : P → Test ι} (reg : Continuous G)
    (c : ι → ι → ι → ℝ) (L : ℝ) (f : Test ι) :
    Continuous (fun p => errorCost c L (G p) f) := by
  have swap (g : Test ι) (i a : ι) : bracketTerm g f i a = bracketTerm f g a i := by
    ext1 w
    change diff g i w * diff f a w = diff f a w * diff g i w
    exact mul_comm _ _
  unfold errorCost orderCost coordCost
  apply Continuous.add
  · exact ((momentContinuous reg).mul continuous_const).mul continuous_const
  refine continuous_finsetSum _ fun b _ => continuous_finsetSum _ fun a _ =>
    continuous_finsetSum _ fun i _ => ?_
  simp_rw [swap]
  exact continuous_const.mul (((massContinuous (bracketTermContinuous reg f a i) 1).mul
    continuous_const).div_const _)

variable {σ : Type} [Fintype σ] [Nonempty σ]

theorem uniformSpin {o : ι → Op (Row σ)} {c : ι → ι → ι → ℝ}
    (ho : ∀ i, IsSelfAdjoint (o i)) (law : LieLaw o 1 c) {n : ℕ} (hn : 0 < n)
    {H : Test ι} (hf : ∀ y, conj (H y) = H y)
    {K : Set P} (hk : IsCompact K) (C G : P → Test ι) (rg : Continuous G)
    (X : ℝ → Space ι → Space ι) (start : ∀ x, X 0 x = x)
    (group : ∀ t s x, X (t+s) x = X t (X s x))
    (d : ∀ x, HasDerivAt (fun s => X s x) (velocity (scaled n c) H x) 0)
    {F : ℝ → P → Test ι} (reg : Continuous (Function.uncurry F))
    (pull : ∀ t p x, F t p x = jointSymbol (scaled n c) H (C p) (G p) (X t x)) (T A : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ J : ℕ, 0 < J → ∀ x : ι → ℝ, ∀ v : Many σ (n*J),
      ‖v‖ = 1 → (J : ℝ) * second (average o (n*J)) x v ≤ A →
      ∀ t, |t| ≤ T → ∀ p ∈ K,
      let O := average o (n*J)
      let U := flow (generator O H J) t
      |strength (joint O J H (C p) (G p)) (U v) J -
        Real.sqrt J * ‖horizontal v (linear O (F t p) x v)‖| ≤ R / Real.sqrt J := by
  let L := ∑ i, ‖o i‖
  have hl : 0 ≤ L := by unfold L; positivity
  let k := scaled n c
  obtain ⟨B,hB,h⟩ := uniformCost hk reg k L T H
  obtain ⟨D,hD⟩ := (hk.image (leftContinuous rg k L H)).bddAbove
  obtain ⟨M,hM⟩ := (((isCompact_Icc (a := -T) (b := T)).prod hk).image
    ((massContinuous reg 2).mul (continuous_const (y := A)))).bddAbove
  refine ⟨max 0 (D + T*B + M/2), le_max_left _ _, ?_⟩
  intro J hj x v hv ha t ht p hp O U
  have j : 0 < (J : ℝ) := by exact_mod_cast hj
  have so : ∀ i, IsSelfAdjoint (O i) := SpinRows.hermitian ho _
  have alg : LieLaw O J k := averageLaw law hn hj
  have op (i : ι) : ‖O i‖ ≤ L := (uniform o (Nat.mul_pos hn hj) i).trans
    (Finset.single_le_sum (f := fun a => ‖o a‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i))
  have hr : Continuous (fun s => F s p) := reg.comp (continuous_id.prodMk continuous_const)
  have e := pulseError so alg op j hl hf (C p) (G p) X start group d hr
    (fun s => pull s p) (t := t) (B := B) (fun r hr => h r (hr.trans ht) p hp) x v hv
  have cm : SpinMoments.mass (F t p) 2 * A ≤ M := hM ⟨(t,p), ⟨abs_le.mp ht, hp⟩,rfl⟩
  have cg : errorCost k L (G p) H ≤ D := hD ⟨p,hp,rfl⟩
  have scale := (mul_le_mul_of_nonneg_left ha (SpinMoments.massNonneg (F t p) 2)).trans cm
  have total := e.trans ((add_le_add (add_le_add cg (mul_le_mul_of_nonneg_right ht hB))
    (div_le_div_of_nonneg_right scale (by norm_num : (0:ℝ) ≤ 2))).trans (le_max_right 0 _))
  rw [show U = _ from (rfl : U = flow (generator O H J) t), moveState (generatorSkew so H hf J)]
  exact compareStrength (A := evolved O J H (C p) (G p) t) hv _ _ j total

end Gravity.ClockSymbol
