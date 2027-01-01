module
public import Gravity.SpinRows

/-! Occupation vectors in the actual tensor product of rows. The
normalization ratio follows from the adjoint transition, without a
multinomial formula or an assumed bosonic representation. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockOccupation
open SpinRows SpinWave Function Finset Filter Topology
open scoped ComplexInnerProductSpace

variable {σ : Type} [Fintype σ] [DecidableEq σ] {N : ℕ}

def occ (w : Fin N → σ) (k : σ) := ∑ j, if w j = k then 1 else 0

def sector (N : ℕ) (c : σ → ℕ) : Many σ N :=
  WithLp.toLp 2 fun w => if occ w = c then 1 else 0

def ket (N : ℕ) (c : σ → ℕ) : Many σ N :=
  ‖sector N c‖⁻¹ • sector N c

def unitOp (a b : σ) : Op (Row σ) :=
  LinearMap.toContinuousLinearMap {
    toFun v := EuclideanSpace.single b (v a)
    map_add' := by
      intro v w
      ext k
      by_cases h : k = b <;> simp [h]
    map_smul' := by
      intro z v
      ext k
      by_cases h : k = b <;> simp [h] }

def move (N : ℕ) (a b : σ) : Op (Many σ N) :=
  ∑ j : Fin N, site j (unitOp a b)

def Transfer (a b : σ) (c d : σ → ℕ) :=
  ∀ k, d k + (if a = k then 1 else 0) = c k + (if b = k then 1 else 0)

omit [Fintype σ] in
theorem updateOcc (w : Fin N → σ) (j : Fin N) (a k : σ) :
    occ (update w j a) k + (if w j = k then 1 else 0) =
    occ w k + (if a = k then 1 else 0) := by
  unfold occ
  rw [← add_sum_erase _ _ (mem_univ j), ← add_sum_erase _ (fun i => if w i = k then 1 else 0)
    (mem_univ j), update_self]
  have e : (∑ i ∈ univ.erase j, if update w j a i = k then 1 else 0) =
      ∑ i ∈ univ.erase j, if w i = k then 1 else 0 :=
    sum_congr rfl fun i hi => by rw [update_of_ne (mem_erase.mp hi).1]
  rw [e]
  omega

omit [Fintype σ] in
theorem shift {a b : σ} {c d : σ → ℕ} (h : Transfer a b c d) (w : Fin N → σ)
    (j : Fin N) (e : w j = b) : occ (update w j a) = c ↔ occ w = d := by
  constructor
  · intro x
    funext k
    have r := updateOcc w j a k
    rw [x, e] at r
    exact Nat.add_right_cancel (r.symm.trans (h k).symm)
  · intro x
    funext k
    have r := updateOcc w j a k
    rw [x, e] at r
    exact Nat.add_right_cancel (r.trans (h k))

theorem sectorAction {a b : σ} {c d : σ → ℕ} (h : Transfer a b c d) :
    move N a b (sector N c) = (d b : ℂ) • sector N d := by
  refine PiLp.ext fun w => ?_
  have term (j : Fin N) :
      site j (unitOp a b) (sector N c) w =
        ((if w j = b then 1 else 0 : ℕ) : ℂ) * (sector N d w) := by
    change EuclideanSpace.single b (sector N c (update w j a)) (w j) = _
    by_cases e : w j = b
    · rw [ite_eq_left e]
      change (EuclideanSpace.single b (if occ (update w j a) = c then 1 else 0)) (w j) =
        ((1 : ℕ) : ℂ) * (if occ w = d then 1 else 0)
      rw [if_congr (shift h w j e) rfl rfl, e]
      simp
    · simp [e]
  rw [move, evalSum]
  have ev (f : Fin N → Many σ N) : (∑ j, f j) w = ∑ j, f j w :=
    map_sum (EuclideanSpace.proj (𝕜 := ℂ) w) f _
  rw [ev]
  simp only [term, ← Finset.sum_mul, ← Nat.cast_sum]
  change (occ w b : ℂ) * (if occ w = d then 1 else 0) =
    (d b : ℂ) * (if occ w = d then 1 else 0)
  by_cases e : occ w = d <;> simp [e]

theorem adjoint (a b : σ) (v u : Many σ N) :
    ⟪move N a b v, u⟫ = ⟪v, move N b a u⟫ := by
  let : Nonempty σ := ⟨a⟩
  rw [move, move, evalSum, evalSum, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  apply mul_left_cancel₀ (show (Fintype.card σ : ℂ) ≠ 0 by exact_mod_cast Fintype.card_ne_zero)
  rw [← innerSlice j, ← innerSlice j]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [onSlice, onSlice]
  change ⟪EuclideanSpace.single b (slice j v w a), slice j u w⟫ =
    ⟪slice j v w, EuclideanSpace.single a (slice j u w b)⟫
  rw [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right]
  simp [mul_comm]

theorem ratio {a b : σ} {c d : σ → ℕ} (h : Transfer a b c d) :
    (d b : ℝ) * ‖sector N d‖^2 = (c a : ℝ) * ‖sector N c‖^2 := by
  have r := adjoint a b (sector N c) (sector N d)
  rw [sectorAction h, sectorAction (show Transfer b a d c from fun k => (h k).symm),
    inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at r
  simpa [sq, ← Complex.ofReal_mul] using congrArg Complex.re r

theorem unit {c : σ → ℕ} (w : Fin N → σ) (h : occ w = c) :
    ‖ket N c‖ = 1 := by
  have pos : sector N c ≠ 0 := by
    intro e
    have t := congrArg (fun v : Many σ N => v w) e
    change (if occ w = c then (1 : ℂ) else 0) = 0 at t
    simp [h] at t
  rw [ket, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr pos)]

theorem orthogonal {c d : σ → ℕ} (ne : c ≠ d) : ⟪ket N c, ket N d⟫ = 0 := by
  rw [ket, ket, ← Complex.coe_smul, ← Complex.coe_smul, inner_smul_left, inner_smul_right]
  suffices ⟪sector N c, sector N d⟫ = 0 by simp [this]
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun w _ => ?_
  change ⟪(if occ w = c then 1 else 0 : ℂ), (if occ w = d then 1 else 0 : ℂ)⟫ = 0
  by_cases e : occ w = c <;> simp [e, ne]

theorem transition {a b : σ} {c d : σ → ℕ} (h : Transfer a b c d) (ab : a ≠ b) :
    move N a b (ket N c) = Real.sqrt ((c a : ℝ) * (c b + 1)) • ket N d := by
  have hd : d b = c b + 1 := by simpa [ab] using h b
  have p : 0 < (d b : ℝ) := by rw [hd]; positivity
  have r := ratio (N := N) h
  rw [ket, ket, show move N a b (‖sector N c‖⁻¹ • sector N c) =
      ‖sector N c‖⁻¹ • move N a b (sector N c) from
      ((move N a b).restrictScalars ℝ).map_smul _ _, sectorAction h,
    show (d b : ℂ) = ((d b : ℝ) : ℂ) by simp, Complex.coe_smul, smul_smul, smul_smul]
  by_cases z : sector N d = 0
  · simp [z]
  have pos := norm_pos_iff.mpr z
  have nz : 0 < ‖sector N c‖ := by
    by_contra! he
    have zero := le_antisymm he (norm_nonneg _)
    have t := mul_pos p (sq_pos_of_pos pos)
    rw [r, zero] at t
    simp at t
  congr 1
  rw [show (c b : ℝ)+1 = d b by simp [hd]]
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  field_simp
  nlinarith [congrArg ((d b : ℝ) * ·) r]

/-- Exact creation coefficient after division by √N. Here a labels the
reference row and k is the total population outside that row. -/
theorem creation {a b : σ} {c d : σ → ℕ} (h : Transfer a b c d) (ab : a ≠ b)
    (hn : 0 < N) (k : ℕ) (fill : c a + k = N) :
    (Real.sqrt N)⁻¹ • move N a b (ket N c) =
      (Real.sqrt (1 - (k:ℝ)/N) * Real.sqrt ((c b:ℝ)+1)) • ket N d := by
  have hn' : (N : ℝ) ≠ 0 := by positivity
  have eq : 1 - (k:ℝ)/N = (c a : ℝ)/N := by
    rw [← div_self hn', ← sub_div]
    congr 1
    exact sub_eq_of_eq_add (by exact_mod_cast fill.symm)
  rw [transition h ab, smul_smul, eq, Real.sqrt_div (by positivity),
    Real.sqrt_mul (by positivity)]
  congr 1
  ring

theorem boundedOccupation (k l : ℕ) :
    Tendsto (fun N : ℕ => Real.sqrt (1 - (k:ℝ)/N) * Real.sqrt ((l:ℝ)+1)) atTop
      (𝓝 (Real.sqrt ((l:ℝ)+1))) := by
  have h := tendsto_const_nhds (x := (1:ℝ)) |>.sub
    (tendsto_const_nhds (x := (k:ℝ)) |>.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  simpa using h.sqrt.mul_const (Real.sqrt ((l:ℝ)+1))


theorem realizes (c : σ → ℕ) (fill : ∑ i, c i = N) : ∃ w : Fin N → σ, occ w = c := by
  let e : Fin N ≃ Σ i, Fin (c i) := Fintype.equivOfCardEq (by simp [Fintype.card_sigma, fill])
  refine ⟨fun i => (e i).1, ?_⟩
  funext k
  change (∑ j, if (e j).1 = k then 1 else 0 : ℕ) = c k
  rw [e.sum_comp (fun j => if j.1 = k then (1 : ℕ) else 0), Fintype.sum_sigma]
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ h; simp [h]
  · simp

theorem number (a : σ) (c : σ → ℕ) :
    move N a a (ket N c) = (c a : ℂ) • ket N c := by
  have h := sectorAction (N := N) (show Transfer a a c c from fun _ => rfl)
  rw [ket, show move N a a (‖sector N c‖⁻¹ • sector N c) =
      ‖sector N c‖⁻¹ • move N a a (sector N c) from
      ((move N a a).restrictScalars ℝ).map_smul _ _, h, smul_comm]

variable {τ : Type} [Fintype τ]

def embed (N : ℕ) (c : τ → σ → ℕ) (v : Row τ) := ∑ i, v i • ket N (c i)

/-- The embedding preserves every finite superposition. The same
embedded state can therefore be used for all pulse directions. -/
theorem isometric (c : τ → σ → ℕ) (fill : ∀ i, ∑ k, c i k = N)
    (distinct : Injective c) (v w : Row τ) :
    ⟪embed N c v, embed N c w⟫ = ⟪v, w⟫ := by
  classical
  rw [embed, embed, sum_inner, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · obtain ⟨z, hz⟩ := realizes _ (fill i)
    rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, unit z hz]
    simp [RCLike.inner_apply, mul_comm]
  · intro j _ h
    rw [inner_smul_left, inner_smul_right, orthogonal (distinct.ne h.symm)]
    simp
  · simp

/-- Creation on an arbitrary finite occupation support. -/
theorem superposition {a b : σ} (ab : a ≠ b) (hn : 0 < N)
    (c d : τ → σ → ℕ) (k : τ → ℕ) (fill : ∀ i, c i a + k i = N)
    (step : ∀ i, Transfer a b (c i) (d i)) (v : Row τ) :
    (Real.sqrt N)⁻¹ • move N a b (embed N c v) =
      ∑ i, v i • ((Real.sqrt (1 - (k i:ℝ)/N) * Real.sqrt ((c i b:ℝ)+1)) • ket N (d i)) := by
  rw [embed, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_comm, creation (step i) ab hn _ (fill i)]

end Gravity.ClockOccupation
