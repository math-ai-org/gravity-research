module
public import Gravity.ClockGram

/-! Uniform replica limit of the measured joint pulse for a finite
occupation preparation. The limiting matrix is computed from its amplitudes. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockPackets
open ClockOccupation ClockTruncation ClockFock SpinRows SpinWave Filter Topology
open scoped ComplexInnerProductSpace

variable {σ : Type} [Fintype σ] [DecidableEq σ]

open ClockSymbol SpinFourier Set
open scoped ComplexConjugate
variable {ι : Type} [Fintype ι] [DecidableEq ι] {o : ι → Op (One σ)}
  {u : Family σ} {x : Amplitudes σ}

def slope (o : ι → Op (One σ)) (F : Test ι) (i : ι) := diff F i (point (centerPoint o))

def predicted (o : ι → Op (One σ)) (x : Amplitudes σ) (n : ℕ) (F : Test ι) :=
  Real.sqrt (quadratic (covariance o x) (slope o F)) / Real.sqrt n

def measured (o : ι → Op (One σ)) (u : Family σ) (n J : ℕ) (H C G : Test ι) (t : ℝ) :=
  let O := average o (n*J)
  strength (joint O J H C G) (flow (generator O H J) t (u (n*J))) J

theorem rescale (ho : ∀ i, IsSelfAdjoint (o i)) (u : Family σ) {n J : ℕ}
    (hn : 0 < n) (hj : 0 < J) (F : Test ι) :
    let N := n*J
    Real.sqrt J * ‖horizontal (u N) (linear (average o N) F (centerPoint o) (u N))‖ =
      ‖∑ i, slope o F i • vector o u N i‖ / Real.sqrt n := by
  intro N
  have pos : 0 < N := Nat.mul_pos hn hj
  have e : (∑ i, slope o F i • vector o u N i) =
      Real.sqrt N • horizontal (u N) (linear (average o N) F (centerPoint o) (u N)) := by
    simp only [linear, map_sum, map_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [vector, ← scaledAverage ho pos,
      show ∀ w, horizontal (u N) (Real.sqrt N • w) = Real.sqrt N • horizontal (u N) w from
        fun w => ((horizontal (u N)).restrictScalars ℝ).map_smul _ _, smul_comm]
    rfl
  rw [e, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), eq_div_iff (by positivity)]
  have r : Real.sqrt N = Real.sqrt n * Real.sqrt J := by
    rw [show N = n*J from rfl, Nat.cast_mul, Real.sqrt_mul (by positivity)]
  rw [r]
  ring

variable {P : Type} [TopologicalSpace P] [FirstCountableTopology P]

omit [FirstCountableTopology P] in
theorem slopeBound {K : Set P} (hk : IsCompact K) {F : ℝ → P → Test ι}
    (reg : Continuous (Function.uncurry F)) (o : ι → Op (One σ)) (T : ℝ) :
    ∃ M : ℝ, ∀ t, |t| ≤ T → ∀ p ∈ K, ∀ i, ‖slope o (F t p) i‖ ≤ M := by
  have h (i : ι) : Continuous (fun z : ℝ × P => diff (F z.1 z.2) i) :=
    ((SchwartzMap.evalCLM ℝ _ _ (axis i) ∘L SchwartzMap.fderivCLM ℝ _ _).continuous).comp reg
  have hv (i : ι) : Continuous (fun z : ℝ × P => ‖slope o (F z.1 z.2) i‖) :=
    (((SchwartzMap.toBoundedContinuousFunctionCLM ℝ (Space ι) ℂ).continuous.comp (h i)).eval
      (continuous_const (y := point (centerPoint o)))).norm
  have hc := continuous_finsetSum Finset.univ (fun i _ => hv i)
  obtain ⟨M,hM⟩ := (((isCompact_Icc (a := -T) (b := T)).prod hk).image hc).bddAbove
  refine ⟨M, fun t ht p hp i => ?_⟩
  exact (Finset.single_le_sum (f := fun j => ‖slope o (F t p) j‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ i)).trans (hM ⟨(t,p), ⟨abs_le.mp ht,hp⟩,rfl⟩)

theorem replica {c : ι → ι → ι → ℝ}
    (ho : ∀ i, IsSelfAdjoint (o i)) (law : LieLaw o 1 c) {n : ℕ} (hn : 0 < n)
    {H : Test ι} (hf : ∀ y, conj (H y) = H y)
    {K : Set P} (hk : IsCompact K) (C G : P → Test ι) (rg : Continuous G)
    (X : ℝ → Space ι → Space ι) (start : ∀ x, X 0 x = x)
    (group : ∀ t s x, X (t+s) x = X t (X s x))
    (d : ∀ x, HasDerivAt (fun s => X s x) (velocity (scaled n c) H x) 0)
    {F : ℝ → P → Test ι} (reg : Continuous (Function.uncurry F))
    (pull : ∀ t p x, F t p x = jointSymbol (scaled n c) H (C p) (G p) (X t x))
    (a : Tracks u x) (unit : ∀ᶠ N in atTop, ‖u N‖ = 1) (T : ℝ) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ J in atTop,
      ∀ t, |t| ≤ T → ∀ p ∈ K,
      |measured o u n J H (C p) (G p) t - predicted o x n (F t p)| ≤ e J := by
  obtain ⟨A, ha⟩ := atCopies ho a hn
  obtain ⟨R,_,err⟩ := uniformSpin ho law hn hf hk C G rg X start group d reg pull T A
  obtain ⟨M,hM⟩ := slopeBound hk reg o T
  have l : Tendsto (fun J : ℕ => R / Real.sqrt J) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop _
  have r : Tendsto (fun J => Real.sqrt (M^2 * deviation o u x (n*J)) / Real.sqrt n) atTop
      (𝓝 0) := by
    simpa [Function.comp_def] using
      ((((gramLimit a o).comp (copies hn)).const_mul (M^2)).sqrt.div_const (Real.sqrt n))
  refine ⟨_, by simpa using l.add r, ?_⟩
  filter_upwards [ha, (copies hn).eventually unit, eventually_gt_atTop 0] with J hJ hu hj t ht p hp
  have e := err J hj (centerPoint o) (u (n*J)) hu hJ t ht p hp
  dsimp only at e
  have s := rescale ho u hn hj (F t p)
  dsimp only at s
  rw [s] at e
  refine (abs_sub_le _ _ _).trans (add_le_add e ?_)
  rw [predicted, ← sub_div, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact div_le_div_of_nonneg_right (uniformGram o u x _ _ (hM t ht p hp)) (Real.sqrt_nonneg _)

end Gravity.ClockPackets
