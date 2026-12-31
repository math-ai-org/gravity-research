module
public import Gravity.TorusConsistency

/-! The finite device and the trajectory stay fixed as the Sobolev
index changes. Extra derivatives cost powers of the cutoff on the
retained modes. The omitted modes are estimated on the reference. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusOrders
variable {profile : TorusScheme.Profile} [TorusScheme.Coding profile]
open TorusModes TorusEmbedding TorusGradient TorusTail TorusConsistency
open TorusLimit TorusScheme TorusLegendre SpinContinuum Realization SpinRealization Filter
open scoped Topology

theorem add (r s : ℕ) (x : Phase) : smoother (r+s) x = smoother r (smoother s x) := by
  have e (u : H) : lower (r+s) u = lower r (lower s u) := by
    refine lp.ext (funext fun j => ?_)
    simp only [lower,applyMul,factor,pow_add,mul_inv_rev]
    ring
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ H H).injective
  exact Prod.ext (e x.fst) (e x.snd)

theorem injective (r : ℕ) : Function.Injective (smoother r) := by
  have e : Function.Injective (lower r) := by
    intro x y h
    refine lp.ext (funext fun j => ?_)
    exact mul_left_cancel₀ (inv_ne_zero (pos r j).ne')
      (congrArg (fun z : H => z j) h)
  intro x y h
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ H H).injective
  exact Prod.ext (e (congrArg WithLp.fst h)) (e (congrArg WithLp.snd h))

theorem lowerEmbed (s r m : ℕ) (z : Modes m) :
    smoother r (embed (s+r) m z) = embed s m z := by
  have e (k : ℕ) (x : low m → ℝ) :
      lower r (extend m (fun i => factor (k+r) i.val * x i)) =
        extend m (fun i => factor k i.val * x i) := by
    rw [lowerExt]
    refine congrArg (extend m) (funext fun i => ?_)
    rw [show factor (k+r) i.val = factor r i.val * factor k i.val by
      rw [factor,add_comm,pow_add]; rfl, mul_assoc,inv_mul_cancel_left₀ (pos _ _).ne']
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ H H).injective
  have a := e (s+1) (fun i => (z i).re)
  rw [show s+1+r = s+r+1 by omega] at a
  exact Prod.ext a (e s (fun i => (z i).im))

theorem supported (s m : ℕ) (z : Modes m) :
    hard m (embed s m z) = embed s m z := by
  have e (x : low m → ℝ) : multiplier (mask m) (maskBound m) (extend m x) = extend m x := by
    apply extH m
    · intro i; simp [applyMul,mask,i.property]
    · intro j h; rw [applyMul,outside _ _ _ h,mul_zero]
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ H H).injective
  exact Prod.ext (e _) (e _)

def rate := 1 + 2*unit

theorem ratePos : 0 < rate := by have := unitPos; unfold rate; positivity

theorem upper {m : ℕ} (hm : 0 < m) (j : Label) (hj : j ∈ low m) :
    weight j ≤ rate * m := by
  have hu := unitPos
  have hw : 0 ≤ frequency j := mul_nonneg hu.le (norm_nonneg _)
  have cmp : frequency j ≤ unit * (2*m) := mul_le_mul_of_nonneg_left (le_of_lt hj) hu.le
  have e : weight j ≤ 1 + frequency j :=
    Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  unfold rate
  have one : (1:ℝ) ≤ m := by exact_mod_cast hm
  linarith

theorem costH {m : ℕ} (hm : 0 < m) (r : ℕ) (x : H) :
    ‖multiplier (mask m) (maskBound m) x‖ ≤ (rate*m)^r * ‖lower r x‖ := by
  have hp := ratePos
  rw [← Real.norm_of_nonneg (by positivity : 0 ≤ (rate*m)^r),← norm_smul]
  refine lp.norm_mono (by norm_num) (fun j => ?_)
  change ‖mask m j * x j‖ ≤ ‖(rate*m)^r * ((factor r j)⁻¹ * x j)‖
  by_cases hj : j ∈ low m
  · rw [mask,ite_eq_left hj,one_mul,← mul_assoc,norm_mul,Real.norm_of_nonneg
      (mul_nonneg (by positivity) (inv_pos.mpr (pos _ _)).le)]
    apply le_mul_of_one_le_left (norm_nonneg _)
    rw [← div_eq_mul_inv]
    exact (one_le_div (pos _ _)).mpr
      (pow_le_pow_left₀ (zero_le_one.trans (oneWeight j)) (upper hm j hj) r)
  · rw [mask,ite_eq_right hj,zero_mul,norm_zero]
    exact norm_nonneg _

theorem cost {m : ℕ} (hm : 0 < m) (r : ℕ) (x : Phase) :
    ‖hard m x‖ ≤ (rate*m)^r * ‖smoother r x‖ := by
  have hp := ratePos
  apply le_of_sq_le_sq _ (by positivity)
  rw [WithLp.prod_norm_sq_eq_of_L2,mul_pow,WithLp.prod_norm_sq_eq_of_L2,mul_add,
    ← mul_pow,← mul_pow]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (costH hm r x.fst) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (costH hm r x.snd) 2)


theorem loss {m : ℕ} (hm : 0 < m) (s r k : ℕ) (z : Modes m) (x : Phase) :
    ‖embed r m z - smoother s (smoother k x)‖ ≤
      (rate*m)^r * ‖embed s m z - smoother (r+k) x‖ + tail k m * ‖x‖ := by
  have h := cost hm r (embed (s+r) m z - smoother k x)
  rw [map_sub,map_sub,supported,lowerEmbed,← add] at h
  have e := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h (projection hm k x))
  have d := (smoother s).le_opNorm (embed (s+r) m z - smoother k x)
  have bound : ‖smoother s‖ ≤ 1 := liftContract fun _ => contract _
  have small := d.trans (mul_le_of_le_one_left (norm_nonneg _) bound)
  rw [map_sub,Nat.add_comm s r,lowerEmbed] at small
  rw [Nat.add_comm s r] at e
  exact small.trans e

def Rapid (s : ℕ) (U : ℝ → Phase) (Z : ∀ m, ℝ → Modes m) (T : Slab) :=
  ∀ k : ℕ, 0 < k → ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ m in atTop, ∀ t, t ∈ T.closed →
    ‖embed s m (Z m t) - U t‖ ≤ K / (m:ℝ)^k

variable {s : ℕ} {C : Coefficients} {T : Slab} {Z : ∀ m, ℝ → Modes m} {U : ℝ → Phase}

theorem changeOrder (high : ∀ d, Bounded U T d) (rates : Rapid s U Z T) (r : ℕ) :
    ∃ W : ℝ → Phase, (∀ t, t ∈ T.closed → smoother r (W t) = smoother s (U t)) ∧
      Rapid r W Z T := by
  obtain ⟨_,_,reg⟩ := high r
  have ex (t : ℝ) : ∃ w, t ∈ T.closed → U t = smoother r w := by
    by_cases h : t ∈ T.closed
    · obtain ⟨w,e,_⟩ := reg t h
      exact ⟨w,fun _ => e⟩
    exact ⟨0,fun a => (h a).elim⟩
  choose w hw using ex
  refine ⟨fun t => smoother s (w t),fun t ht => ?_,fun k hk => ?_⟩
  · rw [hw t ht,← add,← add,Nat.add_comm]
  obtain ⟨A,ha,reg'⟩ := high (r+k)
  obtain ⟨K,hk',rate'⟩ := rates (r+k) (by omega)
  have hu := unitPos
  have hp := ratePos
  refine ⟨rate^r*K + (unit^k)⁻¹*A,by positivity,?_⟩
  filter_upwards [rate',eventually_gt_atTop 0] with m hm pos
  intro t ht
  obtain ⟨x,e,hx⟩ := reg' t ht
  have eq : w t = smoother k x := injective r (by rw [← add,← hw t ht,e])
  have a := hm t ht
  rw [e] at a
  rw [eq]
  refine (loss pos s r k _ x).trans ((add_le_add
    (mul_le_mul_of_nonneg_left a (by positivity))
    (mul_le_mul_of_nonneg_left hx (by unfold tail; positivity))).trans_eq ?_)
  rw [tail,pow_add,mul_pow,mul_pow]
  have pm : (m:ℝ) ≠ 0 := by positivity
  field_simp

theorem uniform (rates : Rapid s U Z T) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ t, t ∈ T.closed → ‖embed s m (Z m t) - U t‖ < ε := by
  obtain ⟨K,_,h⟩ := rates 1 zero_lt_one
  have small : Tendsto (fun m : ℕ => K / (m:ℝ)^1) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := K)).div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [h,small.eventually (gt_mem_nhds hε)] with m a b
  exact fun t ht => (a t ht).trans_lt b

def All (D : ∀ m, Apparatus s C m) (U : ℝ → Phase) (Z : ∀ m, ℝ → Modes m) (T : Slab) :=
  ∀ r : ℕ, ∃ W : ℝ → Phase, (∀ t, t ∈ T.closed → smoother r (W t) = smoother s (U t)) ∧
    Rapid r W Z T ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ J : ℕ,
      TorusDecode.count (D m) ≤ (J:ℝ) → ∀ t, t ∈ T.closed →
        ‖embed r m (TorusDecode.decode (D m) J (Z m 0) t) - W t‖ < ε

theorem joint {D : ∀ m, Apparatus s C m} (high : ∀ d, Bounded U T d)
    (rates : Rapid s U Z T)
    (traj : ∀ᶠ m in atTop, Trajectory (chart m) (domain (system s C) s m)
      (restricted (resolution s C) m) (Z m) T)
    (base : Joint s C D Z U T) : All D U Z T := by
  intro r
  obtain ⟨W,e,rate'⟩ := changeOrder high rates r
  refine ⟨W,e,rate',fun ε hε => ?_⟩
  have grows : Tendsto rows atTop atTop :=
    tendsto_atTop_mono (f := id) (fun m => by change m ≤ 8*m + 2; omega) tendsto_id
  have big : Tendsto (fun m => (rows m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp grows
  filter_upwards [traj,base 1 zero_lt_one,uniform rate' _ (half_pos hε),
      grows.eventually (eventually_ge_atTop r),
      big.inv_tendsto_atTop.eventually (gt_mem_nhds (half_pos hε))] with m tr h near hr sm
  intro J large t ht
  have a := (TorusDecode.compare (D m) (regular _ _ m) tr J ht r).trans
    ((h J large t ht).1 (r+1) (Nat.succ_le_succ hr))
  refine (norm_sub_le_norm_sub_add_norm_sub _ (embed r m (Z m t)) _).trans_lt ?_
  exact (add_lt_add (a.trans_lt sm) (near t ht)).trans_eq (add_halves ε)

end Gravity.TorusOrders
