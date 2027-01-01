module
public import Gravity.ClockPackets

/-! The reverse occupation transition, including the vacuum boundary. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockPackets
open ClockOccupation ClockTruncation ClockFock SpinRows SpinWave Filter Topology
open scoped ComplexInnerProductSpace

variable {σ : Type} [Fintype σ] [DecidableEq σ]

open Function

def lower (b : σ) (n : Index σ) : Index σ := update n b (n b - 1)

omit [Fintype σ] in
theorem restore (b : σ) (n : Index σ) (h : n b ≠ 0) : raise b (lower b n) = n := by
  funext i
  by_cases e : i = b
  · subst i; simp [raise, lower]; omega
  · simp [raise, lower, e, Ne.symm e]

omit [Fintype σ] in
theorem eraseRaise (b : σ) (n : Index σ) : lower b (raise b n) = n := by
  funext i
  by_cases e : i = b <;> simp [lower, raise, e, Ne.symm]

theorem applyCreate (b : σ) (n : Index σ) :
    applyShift (create b) (basis n) = (Real.sqrt ((n b:ℝ)+1) : ℂ) • basis (raise b n) := by
  funext m
  change (Real.sqrt (m b) : ℂ) * basis n (lower b m) = _ * basis (raise b n) m
  by_cases e : raise b n = m
  · subst m
    simp [eraseRaise, basis, show raise b n b = n b + 1 by simp [raise]]
  · by_cases z : m b = 0
    · simp [basis, e, z]
    have h : n ≠ lower b m := fun r => e (r ▸ restore b m z)
    simp [basis, h, e]

theorem applyDestroy (b : σ) (n : Index σ) :
    applyShift (annihilate b) (basis n) = (Real.sqrt (n b) : ℂ) • basis (lower b n) := by
  have up (m : Index σ) : update m b (m b + 1) = raise b m := by
    funext i
    by_cases e : i = b
    · subst i; simp [raise]
    · simp [e, Ne.symm e, raise]
  funext m
  simp only [applyShift, annihilate, up, Pi.smul_apply, smul_eq_mul]
  by_cases h : n = raise b m
  · subst n
    simp [basis, eraseRaise, show raise b m b = m b + 1 by simp [raise]]
  · by_cases z : n b = 0
    · simp [basis, h, z]
    have ne : lower b n ≠ m := fun e => h ((restore b n z).symm.trans (congrArg (raise b) e))
    simp [basis, h, ne]

theorem emptyMode {τ : Type} [Fintype τ] [DecidableEq τ] {N : ℕ}
    {a : τ} (b : τ) {m : τ → ℕ} (h : m a = 0) : move N a b (ket N m) = 0 := by
  have vanish (w : Fin N → τ) (j : Fin N) : occ (update w j a) ≠ m := by
    intro e
    have t : 1 ≤ occ (update w j a) a := by
      have p := Finset.single_le_sum (f := fun i => if update w j a i = a then 1 else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      simpa [occ] using p
    rw [e, h] at t
    omega
  have v : move N a b (sector N m) = 0 := by
    rw [move, evalSum]
    apply Finset.sum_eq_zero
    intro j _
    refine PiLp.ext fun w => ?_
    change EuclideanSpace.single b (sector N m (update w j a)) (w j) = 0
    have z : sector N m (update w j a) = 0 := ite_eq_right (vanish w j)
    rw [z]
    simp
  rw [ket, show move N a b (‖sector N m‖⁻¹ • sector N m) =
    ‖sector N m‖⁻¹ • move N a b (sector N m) from
      ((move N a b).restrictScalars ℝ).map_smul _ _, v, smul_zero]

theorem forwards (b : σ) (n : Index σ) :
    Tracks (fun N => (Real.sqrt N)⁻¹ • move N none (some b) (atom n N))
      (applyShift (create b) (basis n)) := by
  rw [applyCreate]
  apply (realScale (Tracks.ket (raise b n)) (boundedOccupation (count n) (n b))).equal
  filter_upwards [eventually_gt_atTop (count n)] with N h
  exact (creation (step b h) (by simp) (by omega) (count n) (Nat.sub_add_cancel h.le)).symm

theorem backwards (b : σ) (n : Index σ) :
    Tracks (fun N => (Real.sqrt N)⁻¹ • move N (some b) none (atom n N))
      (applyShift (annihilate b) (basis n)) := by
  rw [applyDestroy]
  by_cases z : n b = 0
  · simp only [z, Nat.cast_zero, Real.sqrt_zero, Complex.ofReal_zero, zero_smul]
    apply Tracks.zero.equal
    filter_upwards with N
    rw [atom, emptyMode none (show fill N n (some b) = 0 from z), smul_zero]
    rfl
  let m := lower b n
  have e : raise b m = n := restore b n z
  have num : count n = count m + 1 := by rw [← e, ClockFock.shift]
  have lim : Tendsto (fun N : ℕ => Real.sqrt (1 - (count m:ℝ)/N) * Real.sqrt (n b)) atTop
      (𝓝 (Real.sqrt (n b))) := by
    have h := tendsto_const_nhds (x := (1:ℝ)) |>.sub
      (tendsto_const_nhds (x := (count m:ℝ)) |>.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
    simpa using h.sqrt.mul_const (Real.sqrt (n b))
  apply (realScale (Tracks.ket m) lim).equal
  filter_upwards [eventually_gt_atTop (count n)] with N h
  have tr := step b (n := m) (N := N) (by omega)
  rw [e] at tr
  have rev : Transfer (some b) none (fill N n) (fill N m) := fun i => (tr i).symm
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have eq : 1 - (count m:ℝ)/N = ((fill N n none:ℝ)+1)/N := by
    conv_lhs => rw [← div_self hn, ← sub_div]
    congr 1
    rw [sub_eq_iff_eq_add]
    exact_mod_cast (show N = fill N n none + 1 + count m by simp [fill]; omega)
  rw [atom, atom, transition rev (by simp), smul_smul, eq, Real.sqrt_div (by positivity),
    Real.sqrt_mul (by positivity)]
  change _ = ((Real.sqrt N)⁻¹ * (Real.sqrt (n b) * _)) • _
  congr 1
  ring

end Gravity.ClockPackets
