module
public import Gravity.TorusScheme
public import Gravity.SpinJoint

/-! The physical coordinates use one pair of observables per real mode.
The copy count uses only their symbols and the finite spin generator. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusDecode
variable {profile : TorusScheme.Profile} [TorusScheme.Coding profile]
open TorusModes TorusEmbedding TorusScheme SpinRealization SpinContinuum SpinJoint Filter
open scoped RealInnerProductSpace Topology

abbrev Index (m : ℕ) := low m × Bool

def test (m : ℕ) (i : Index m) : Modes m →L[ℝ] ℝ :=
  let p : Modes m →ₗ[ℝ] ℂ := {
    toFun := fun z => z i.1
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  (if i.2 then Complex.imCLM else Complex.reCLM).comp p.toContinuousLinearMap

def angular (m : ℕ) (i : Index m) := frequency i.1.val

def square (m r : ℕ) (a : Index m → ℝ) :=
  Real.sqrt (∑ i, (1+(angular m i)^2)^r * (a i)^2)

theorem factorSq (r : ℕ) (i : Label) : (factor r i)^2 = (1+(frequency i)^2)^r := by
  rw [factor,weight,← pow_mul,mul_comm r, pow_mul,Real.sq_sqrt (by positivity)]

theorem sobolevNorm (s m : ℕ) (z : Modes m) :
    ‖embed s m z‖ ≤ square m (s+1) (fun i => test m i z) := by
  rw [square,Real.le_sqrt (norm_nonneg _) (by positivity),Fintype.sum_prod_type,
    WithLp.prod_norm_sq_eq_of_L2,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
  let x : low m → ℝ := fun i => factor (s+1) i.val * (z i).re
  let y : low m → ℝ := fun i => factor s i.val * (z i).im
  change ⟪extend m x,extend m x⟫ + ⟪extend m y,extend m y⟫ ≤ _
  rw [dot,dot,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [get,get,← sq,← sq,Fintype.sum_bool]
  unfold x y
  rw [mul_pow,mul_pow,factorSq,factorSq,add_comm]
  apply add_le_add _ le_rfl
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (le_add_of_nonneg_right (sq_nonneg _)) (Nat.le_succ _)) (sq_nonneg _)

variable {m : ℕ} {K : Set (Modes m)} {H₀ : Modes m → ℝ} (D : Device (chart m) K H₀)

def count := threshold D (test m) (sobolev (rows m) (angular m))

def decode (J : ℕ) (x : Modes m) (t : ℝ) : Modes m :=
  WithLp.toLp 2 fun i =>
    ⟨SpinDecode.read D J x t (test m (i,false)),SpinDecode.read D J x t (test m (i,true))⟩

theorem reads (J : ℕ) (x : Modes m) (t : ℝ) (i : Index m) :
    test m i (decode D J x t) = SpinDecode.read D J x t (test m i) := by
  rcases i with ⟨i,b⟩
  cases b <;> rfl

def stateError (J : ℕ) (Z : ℝ → Modes m) (t : ℝ) (r : ℕ) :=
  square m r (fun i => discrepancy D J Z (test m i) (test m i (Z t)) t)

theorem compare (regular : ∀ x ∈ K, ‖SpinChart.encode (chart m) x‖ < 1)
    {T : Slab} {Z : ℝ → Modes m} (path : Trajectory (chart m) K H₀ Z T)
    (J : ℕ) {t : ℝ} (ht : t ∈ T.closed) (s : ℕ) :
    ‖embed s m (decode D J (Z 0) t) - embed s m (Z t)‖ ≤ stateError D J Z t (s+1) := by
  rw [← map_sub]
  refine (sobolevNorm _ _ _).trans (Real.sqrt_le_sqrt ?_)
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
  dsimp only
  rw [map_sub,reads,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (SpinDecode.readError D regular path J _ ht) 2

theorem joint {s : ℕ} {v : Phase → H} {l : H × H → ℝ}
    (D : ∀ m, Device (chart m) (domain (model s v l) s m)
      (Realization.restricted (scheme s v l) m))
    {Z : ∀ m, ℝ → Modes m} {U : ℝ → Phase} {T : Slab}
    (traj : ∀ᶠ m in atTop, Trajectory (chart m) (domain (model s v l) s m)
      (Realization.restricted (scheme s v l) m) (Z m) T)
    (close : ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ t, t ∈ T.closed → ‖embed s m (Z m t) - U t‖ < ε)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ J : ℕ, count (D m) ≤ (J:ℝ) → ∀ t, t ∈ T.closed →
      (∀ r ≤ rows m + 1, stateError (D m) J (Z m) t r ≤ (rows m:ℝ)⁻¹) ∧
      ‖embed s m (decode (D m) J (Z m 0) t) - U t‖ < ε := by
  have grows : Tendsto rows atTop atTop :=
    tendsto_atTop_mono (f := id) (fun m => by change m ≤ 8*m + 2; omega) tendsto_id
  have big : Tendsto (fun m => (rows m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp grows
  filter_upwards [traj,close _ (half_pos hε),grows.eventually (eventually_ge_atTop s),
      big.eventually (eventually_ge_atTop T.radius),
      big.inv_tendsto_atTop.eventually (gt_mem_nhds (half_pos hε))] with m tr near hs tm sm
  intro J large t ht
  have h (r : ℕ) (hr : r ≤ rows m + 1) :
      stateError (D m) J (Z m) t r ≤ (rows m:ℝ)⁻¹ :=
    modes (D m) (test m) (rowPos m) (angular m) (regular _ _ m) (smooth _ _ m)
      large tr ht ((Slab.bound ht).trans tm) hr
  refine ⟨h,(norm_sub_le_norm_sub_add_norm_sub _ (embed s m (Z m t)) _).trans_lt ?_⟩
  have e := (compare (D m) (regular _ _ m) tr J ht s).trans (h _ (Nat.succ_le_succ hs))
  exact (add_lt_add (e.trans_lt sm) (near t ht)).trans_eq (add_halves ε)

end Gravity.TorusDecode
