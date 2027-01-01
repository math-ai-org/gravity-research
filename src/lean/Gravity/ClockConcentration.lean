module
public import Gravity.ClockQuadrature
public import Gravity.ClockSpinPulse

/-! The same finite occupation support controls all ordered pairs of
averages, with no independence requirement on the prepared state. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockPackets
open ClockOccupation ClockTruncation ClockFock SpinRows SpinWave Filter Topology
open scoped ComplexInnerProductSpace

variable {σ : Type} [Fintype σ] [DecidableEq σ]

open ClockSymbol

variable {ι : Type} [Fintype ι] {o : ι → Op (One σ)} {u : Family σ} {x : Amplitudes σ}

def centerPoint (o : ι → Op (One σ)) (i : ι) := expect (o i) reference

omit [Fintype ι] in
theorem pairEq (ho : ∀ i, IsSelfAdjoint (o i)) {N : ℕ} (h : 0 < N)
    (v : Many (Option σ) N) (i j : ι) :
    (N:ℝ) • err (average o N) (centerPoint o) (err (average o N) (centerPoint o) v i) j =
      fluct N (o j) (fluct N (o i) v) := by
  have eq (w : Many (Option σ) N) :
      fluct N (o j) (Real.sqrt N • w) = Real.sqrt N • fluct N (o j) w :=
    map_smul ((fluct N (o j)).restrictScalars ℝ) _ _
  rw [← scaledAverage ho h v, eq]
  rw [← scaledAverage ho h, smul_smul, Real.mul_self_sqrt (by positivity)]
  rfl

theorem secondBound (ho : ∀ i, IsSelfAdjoint (o i)) (a : Tracks u x) :
    ∃ B : ℝ, ∀ᶠ N : ℕ in atTop, (N:ℝ) * second (average o N) (centerPoint o) (u N) ≤ B := by
  choose b hb using fun i j => bounded (toModes (toModes a (o i)) (o j))
  refine ⟨∑ i, ∑ j, b i j, ?_⟩
  filter_upwards [eventually_gt_atTop 0,
    eventually_all.mpr (fun i => eventually_all.mpr (hb i))] with N hn h
  rw [second, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have e := h i j
  rw [← pairEq ho hn, norm_smul, Real.norm_of_nonneg (by positivity)] at e
  exact e

theorem concentration (ho : ∀ i, IsSelfAdjoint (o i)) (a : Tracks u x) :
    Tendsto (fun N => ‖err (average o N) (centerPoint o) (u N)‖) atTop (𝓝 0) := by
  choose b hb using fun i => bounded (toModes a (o i))
  let B := ∑ i, |b i|
  have h : Tendsto (fun N : ℕ => B / Real.sqrt N) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop _
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ h
  filter_upwards [eventually_gt_atTop 0, eventually_all.mpr hb] with N hn hN
  have hp : 0 < Real.sqrt N := by positivity
  apply (pi_norm_le_iff_of_nonneg (by unfold B; positivity : 0 ≤ B / Real.sqrt N)).mpr
  intro i
  apply (le_div_iff₀' hp).mpr
  have e := hN i
  rw [← scaledAverage ho hn, norm_smul, Real.norm_of_nonneg hp.le] at e
  exact e.trans ((le_abs_self _).trans (component b i))

theorem copies {n : ℕ} (hn : 0 < n) : Tendsto (fun J : ℕ => n*J) atTop atTop := by
  apply tendsto_atTop_mono (f := fun J : ℕ => J) _ tendsto_id
  exact fun J => Nat.le_mul_of_pos_left J hn

theorem atCopies (ho : ∀ i, IsSelfAdjoint (o i)) (a : Tracks u x) {n : ℕ} (hn : 0 < n) :
    ∃ B : ℝ, ∀ᶠ J : ℕ in atTop,
      (J:ℝ) * second (average o (n*J)) (centerPoint o) (u (n*J)) ≤ B := by
  obtain ⟨B,h⟩ := secondBound ho a
  refine ⟨B, ?_⟩
  filter_upwards [(copies hn).eventually h] with J hj
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_mul_of_pos_left J hn))
    (by unfold second; positivity)).trans hj

end Gravity.ClockPackets
