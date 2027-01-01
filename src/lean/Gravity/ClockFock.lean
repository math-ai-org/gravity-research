module
public import Gravity.ClockTruncation

/-! Embed a fixed finite occupation support into all sufficiently large
tensor powers by filling the unoccupied rows with the reference state. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockFock
open ClockOccupation ClockTruncation SpinRows Filter Topology
open scoped ComplexInnerProductSpace

variable {σ : Type} [Fintype σ] [DecidableEq σ]

def count (n : Index σ) := ∑ i, n i

def fill (N : ℕ) (n : Index σ) : Option σ → ℕ
  | none => N - count n
  | some i => n i

omit [DecidableEq σ] in
theorem entries {N : ℕ} {n : Index σ} (h : count n ≤ N) : ∑ i, fill N n i = N := by
  rw [Fintype.sum_option]
  exact Nat.sub_add_cancel h

def raise (b : σ) (n : Index σ) : Index σ := fun i => n i + if b = i then 1 else 0

theorem shift (b : σ) (n : Index σ) : count (raise b n) = count n + 1 := by
  simp [count, raise, Finset.sum_add_distrib]

theorem step (b : σ) {n : Index σ} {N : ℕ} (hn : count n < N) :
    Transfer none (some b) (fill N n) (fill N (raise b n)) := by
  intro k
  cases k with
  | none => simp [fill, shift]; omega
  | some j => simp [fill, raise]

variable {τ : Type} [Fintype τ]

def states (N : ℕ) (r : τ → Index σ) (v : Row τ) := embed N (fun i => fill N (r i)) v

theorem isometry (r : τ → Index σ) (inj : Function.Injective r) (v : Row τ)
    {N : ℕ} (hn : ∀ i, count (r i) ≤ N) : ‖states N r v‖ = ‖v‖ := by
  have pair : ⟪states N r v, states N r v⟫ = ⟪v, v⟫ := by
    apply isometric _ (fun i => entries (hn i))
    intro i j e
    exact inj (funext fun b => congrFun e (some b))
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm.trans
    ((congrArg Complex.re pair).trans (inner_self_eq_norm_sq (𝕜 := ℂ) _))

/-- Strong convergence on every finite superposition, in the actual
N-row norm. Both vectors depend on N. -/
theorem creationLimit (b : σ) (r : τ → Index σ) (inj : Function.Injective r) (v : Row τ) :
    Tendsto (fun N : ℕ => ‖(Real.sqrt N)⁻¹ • move N none (some b) (states N r v) -
       (∑ i, v i • (Real.sqrt ((r i b:ℝ)+1) • ket N (fill N (raise b (r i)))))‖)
      atTop (𝓝 0) := by
  let diff (N : ℕ) (i : τ) := Real.sqrt (1 - (count (r i):ℝ)/N) *
    Real.sqrt ((r i b:ℝ)+1) - Real.sqrt ((r i b:ℝ)+1)
  let coeff (N : ℕ) : Row τ := WithLp.toLp 2 fun i => v i * (diff N i : ℂ)
  have lim : Tendsto (fun N => ‖coeff N‖) atTop (𝓝 0) := by
    have h : Tendsto (fun N i => v i * (diff N i : ℂ)) atTop (𝓝 (0 : τ → ℂ)) := by
      apply tendsto_pi_nhds.mpr
      intro i
      have u : Tendsto (fun N => diff N i) atTop (𝓝 0) := by
        simpa [diff] using (boundedOccupation (count (r i)) (r i b)).sub_const
          (Real.sqrt ((r i b:ℝ)+1))
      simpa [coeff, Function.comp_def] using!
        ((Complex.continuous_ofReal.tendsto _).comp u).const_mul (v i)
    have hc : Tendsto coeff atTop (𝓝 0) :=
      ((PiLp.continuous_toLp 2 (fun _ : τ => ℂ)).tendsto 0).comp h
    simpa using hc.norm
  apply lim.congr'
  have large : ∀ᶠ N : ℕ in atTop, ∀ i, count (r i) < N :=
    eventually_all.mpr fun i => eventually_gt_atTop _
  filter_upwards [large, eventually_gt_atTop 0] with N hn pos
  have distinct : Function.Injective (fun i => raise b (r i)) := by
    intro i j h
    exact inj (funext fun a => Nat.add_right_cancel (congrFun h a))
  rw [← isometry _ distinct (coeff N) (N := N) (fun i => by rw [shift]; exact hn i)]
  unfold states
  rw [superposition (show none ≠ some b by simp) pos _ (fun i => fill N (raise b (r i)))
    (fun i => count (r i)) (fun i => Nat.sub_add_cancel (hn i).le) (fun i => step b (hn i)),
    ← Finset.sum_sub_distrib]
  congr 1
  unfold embed
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← smul_sub, ← sub_smul, ← Complex.coe_smul, ← mul_smul]
  rfl


def project (v : Index σ → ℂ) (s : Finset (Index σ)) : Row s :=
  WithLp.toLp 2 fun i => v i

omit [Fintype σ] [DecidableEq σ] in
theorem projectedNorm (v : Index σ → ℂ) (s : Finset (Index σ)) :
    ‖project v s‖^2 = ∑ i ∈ s, ‖v i‖^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  conv_rhs => rw [← Finset.sum_attach]
  rfl

/-- A single normalized truncation controls a prescribed quadratic cost
and has a common N-row realization for all the creation modes. -/
theorem prepare {ι : Type} [Fintype ι] (A B : ι → Shift σ) (c : ι → ℂ)
    (v : Index σ → ℂ) (unit : HasSum (fun n => ‖v n‖^2) 1)
    (mean : Summable (fun n => weight n * ‖v n‖^2)) {ε : ℝ} (he : 0 < ε) :
    ∃ s : Finset (Index σ),
      let p := ‖project v s‖⁻¹ • project v s
      ‖p‖ = 1 ∧
      dist (∑ i, c i * (moment (A i) (B i) (cutoff s v) / ((‖project v s‖^2 : ℝ) : ℂ)))
        (∑ i, c i * moment (A i) (B i) v) < ε ∧
      (∀ᶠ N : ℕ in atTop, ‖states N Subtype.val p‖ = 1) ∧
      ∀ b : σ, Tendsto (fun N : ℕ =>
        ‖(Real.sqrt N)⁻¹ • move N none (some b) (states N Subtype.val p) -
          (∑ i : s, p i • (Real.sqrt (((i.val b):ℝ)+1) • ket N (fill N (raise b i.val))))‖)
        atTop (𝓝 0) := by
  have h := (Metric.tendsto_nhds.mp (finiteCost A B c v unit mean) ε he)
  have t : Tendsto (fun s : Finset (Index σ) => ∑ i ∈ s, ‖v i‖^2) atTop (𝓝 1) := unit
  obtain ⟨s, small, pos⟩ := (h.and (t.eventually (lt_mem_nhds zero_lt_one))).exists
  have nz : ‖project v s‖ ≠ 0 := by
    intro z
    rw [← projectedNorm, z] at pos
    norm_num at pos
  refine ⟨s, ?_⟩
  intro p
  have hp : ‖p‖ = 1 := by
    unfold p
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ nz]
  refine ⟨hp, by rw [projectedNorm]; exact small, ?_,
    fun b => creationLimit b _ Subtype.val_injective p⟩
  have large : ∀ᶠ N : ℕ in atTop, ∀ i : s, count i.val ≤ N :=
    eventually_all.mpr fun i => eventually_ge_atTop _
  filter_upwards [large] with N hn
  exact (isometry _ Subtype.val_injective p hn).trans hp

end Gravity.ClockFock
