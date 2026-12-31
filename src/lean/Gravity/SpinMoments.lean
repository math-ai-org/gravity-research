module
public import Gravity.SpinRows

/-! The sum of component norms in §3.3 is paired with the Euclidean
frequency norm. This keeps dimension factors out of the joint bound. -/
noncomputable section
@[expose] public section
namespace Gravity.SpinMoments
open SpinWave SpinFourier SpinRows SpinDynamics MeasureTheory Complex Set
open scoped Real FourierTransform ComplexConjugate ComplexInnerProductSpace

variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]

def radius (w : Space ι) := 2 * π * ‖w‖
def mass (f : Test ι) (r : ℕ) := ∫ w, ‖(𝓕 f) w‖ * radius w ^ r

theorem finite (f : Test ι) (r : ℕ) :
    Integrable (fun w => ‖(𝓕 f) w‖ * radius w ^ r) := by
  simpa only [radius, mul_pow, mul_assoc, mul_left_comm, mul_comm] using
    ((𝓕 f : Test ι).integrable_pow_mul volume r).const_mul ((2*π)^r)

theorem massNonneg (f : Test ι) (r : ℕ) : 0 ≤ mass f r := by
  apply integral_nonneg
  intro w
  unfold radius
  positivity

theorem frequency (w : Space ι) (a : ι) : |freq w a| ≤ radius w := by
  rw [freq, abs_mul, abs_of_pos (by positivity : 0 < 2 * π), ← Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le w a) (by positivity)

def delta (O : ι → Op E) (x : ι → ℝ) (v : E) := ∑ a, ‖err O x v a‖

attribute [local instance] InnerProductSpace.rclikeToReal

theorem phase {O : ι → Op E} (ho : ∀ i, IsSelfAdjoint (O i))
    (x : ι → ℝ) (w : Space ι) (v : E) {s : ℝ} (hs : 0 ≤ s) :
    ‖flow (center O x (freq w)) s v - v‖ ≤ radius w * delta O x v * s := by
  let o := orbit ho x (freq w) v
  have hd := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t _ => (o.ode t).hasDerivWithinAt) (a := 0) (b := s)
    (C := radius w * delta O x v) (fun t _ => by
      rw [o.iso, delta, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      rw [norm_smul, norm_smul, norm_I, one_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (frequency w a) (norm_nonneg _)) s ⟨hs,le_rfl⟩
  rw [o.start, sub_zero] at hd
  exact hd

theorem read {O : ι → Op E} (ho : ∀ i, IsSelfAdjoint (O i)) (f : Test ι)
    (x : ι → ℝ) (v : E) :
    ‖quantize O f v - f (point x) • v‖ ≤ mass f 1 * delta O x v := by
  have hi := (finite f 1).mul_const (delta O x v)
  rw [mass, ← integral_mul_const]
  simp only [pow_one, mul_assoc] at hi ⊢
  refine readBound ho f x v _ hi (fun w => ?_)
  rw [split O x]
  change ‖scalar x _ • flow _ 1 v - scalar x _ • v‖ ≤ _
  rw [← smul_sub, norm_smul, scalar, angle, norm_exp_ofReal_mul_I, one_mul]
  simpa using phase ho x w v zero_le_one

theorem insertion {O : ι → Op E} (ho : ∀ i, IsSelfAdjoint (O i))
    (x : ι → ℝ) (w : Space ι) (v : E) (L : ℝ)
    (op : ∀ i, ‖O i‖ ≤ L) (hx : ∀ i, |x i| ≤ L) (s : ℝ) (hs : s ∈ Icc 0 1) (b : ι) :
    ‖flow (center O x (freq w)) (1-s) (O b (flow (center O x (freq w)) s v)) - x b • v‖ ≤
      (1 + 2*L*radius w)*delta O x v := by
  let U := flow (center O x (freq w))
  have pos := (norm_nonneg _).trans (op b)
  have h := ((O b).le_of_opNorm_le (op b) _).trans
    (mul_le_mul_of_nonneg_left (phase ho x w v hs.1) pos)
  have h' : ‖x b • (U (1-s) v - v)‖ ≤ L * (radius w * delta O x v * (1-s)) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hx b) (phase ho x w v (sub_nonneg.mpr hs.2)) (norm_nonneg _) pos
  have one : ‖O b v - x b • v‖ ≤ delta O x v :=
    Finset.single_le_sum (f := fun a => ‖err O x v a‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ b)
  have eq : U (1-s) (O b (U s v)) - x b • v =
      U (1-s) (O b (U s v - v)) + U (1-s) (O b v - x b • v) + x b • (U (1-s) v - v) := by
    rw [map_sub, map_sub, map_sub, show U (1-s) (x b • v) = x b • U (1-s) v from
      map_smul ((U (1-s)).restrictScalars ℝ) _ _, smul_sub]
    abel
  rw [eq]
  refine (norm_add_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
  rw [isometry (skewCenter ho _ _), isometry (skewCenter ho _ _)]
  have nn : 0 ≤ radius w * delta O x v := mul_nonneg
    (by unfold radius; positivity) ((norm_nonneg _).trans one)
  linarith only [h,h',one,mul_nonneg pos nn]


def coefficient (c : ι → ι → ι → ℝ) (a : ι) := ∑ b, ∑ p, |c p a b|

def rate (f : Test ι) (c : ι → ι → ι → ℝ) (L : ℝ) :=
  (∑ a, coefficient c a) * (mass f 1 + 2 * L * mass f 2)

theorem rateNonneg (f : Test ι) (c : ι → ι → ι → ℝ) {L : ℝ} (hl : 0 ≤ L) :
    0 ≤ rate f c L := by
  have h := massNonneg f 1
  have k := massNonneg f 2
  unfold rate coefficient
  positivity

theorem coefficientBound (c : ι → ι → ι → ℝ) (w : Space ι) (a : ι) :
    (∑ b, |coeff c (freq w) a b|) ≤ coefficient c a * radius w := by
  unfold coefficient coeff
  simp only [Finset.sum_mul]
  refine Finset.sum_le_sum fun b _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (frequency w p) (abs_nonneg _)

theorem drift {O : ι → Op E} {c : ι → ι → ι → ℝ} {J : ℝ}
    (ho : ∀ i, IsSelfAdjoint (O i)) (law : LieLaw O J c)
    (f : Test ι) (hf : ∀ y, conj (f y) = f y)
    (x : ι → ℝ) (v : E) {L : ℝ} (hl : 0 ≤ L)
    (op : ∀ b, ‖O b‖ ≤ L) (hx : ∀ b, |x b| ≤ L) (a : ι) :
    ‖(O a * generator O f J - generator O f J * O a) v - field f c x a • v‖ ≤
      coefficient c a * (mass f 1 + 2*L*mass f 2) * delta O x v := by
  let b := fun w : Space ι =>
    coefficient c a * (radius w ^ 1 + 2*L*radius w ^ 2) * delta O x v
  have eq : (fun w => ‖(𝓕 f) w‖ * b w) =
      fun w => coefficient c a * ((‖(𝓕 f) w‖ * radius w ^ 1) +
        2*L*(‖(𝓕 f) w‖ * radius w ^ 2)) * delta O x v := by
    funext w; unfold b; ring
  have hi : Integrable (fun w => ‖(𝓕 f) w‖ * b w) := by
    rw [eq]
    exact (((finite f 1).add ((finite f 2).const_mul _)).const_mul _).mul_const _
  refine (driftBound ho f hf x v a b hi (fun w => ?_)).trans_eq ?_
  · refine (driftOfInsertion law x (freq w) v _ (insertion ho x w v L op hx) a).trans ?_
    refine (mul_le_mul_of_nonneg_right (coefficientBound c w a) ?_).trans_eq ?_
    · unfold radius delta; positivity
    · unfold b; ring
  · rw [eq, integral_mul_const, integral_const_mul,
      integral_add (finite f 1) ((finite f 2).const_mul _), integral_const_mul]
    rfl

def sumMap (ι E : Type) [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  (PiLp.continuousLinearEquiv 1 ℝ (fun _ : ι => E)).symm.toContinuousLinearMap

theorem comparison {O : ι → Op E} {c : ι → ι → ι → ℝ} {J L : ℝ} {T : Slab}
    (ho : ∀ i, IsSelfAdjoint (O i)) (law : LieLaw O J c)
    (f : Test ι) (hf : ∀ y, conj (f y) = f y) (v : E)
    (hl : 0 ≤ L) (op : ∀ i, ‖O i‖ ≤ L) (x : ℝ → ι → ℝ)
    (hx : ∀ s, s ∈ T.closed → ∀ i, |x s i| ≤ L)
    (ode : ∀ s, s ∈ T.closed → ∀ i, HasDerivAt (fun u => x u i) (field f c (x s) i) s)
    (t : ℝ) (ht : t ∈ T.closed) :
    delta O (x t) (flow (generator O f J) t v) ≤
      delta O (x 0) v * Real.exp (rate f c L * T.radius) := by
  let D := generator O f J
  have hd := generatorSkew ho f hf J
  let A := sumMap ι E
  have eq (s : ℝ) : ‖A (deviation O D v x s)‖ = delta O (x s) (flow D s v) := by
    rw [PiLp.norm_eq_of_L1]
    exact Finset.sum_congr rfl fun a _ => transport D hd _ _ _ _
  have h := both (F := fun s => A (deviation O D v x s))
    (G := fun s => A (velocity O D v (field f c (x s)) s))
    (rateNonneg f c hl) (fun s hs =>
      A.hasFDerivAt.comp_hasDerivAt s (derivative O D v (ode s hs)))
  have e := h (fun s hs => by
    rw [eq, PiLp.norm_eq_of_L1,rate,Finset.sum_mul,Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ => ?_
    change ‖velocity O D v (field f c (x s)) s a‖ ≤ _
    rw [velocity,transport D hd]
    exact drift ho law f hf _ _ hl op (hx s hs) a) t ht
  rw [eq,eq,show flow D 0 v = v by simp [flow]] at e
  exact e


variable {σ : Type} [Fintype σ] [Nonempty σ] {N : ℕ}

theorem centeredNorm {q : Row σ} (hq : ‖q‖ = 1) (A : Op (Row σ)) (j : Fin N) :
    ‖fluctuations A q j‖ ≤ ‖A‖ := by
  have mean : ⟪power q N, site j A (power q N)⟫ = ⟪q,A q⟫ := by
    rw [power,siteTensor,factor,Finset.prod_eq_single j]
    · rw [Function.update_self]
    · intro k _ ne
      rw [Function.update_of_ne ne,inner_self_eq_norm_sq_to_K,hq]
      simp
    · simp
  have h := (site j A).le_of_opNorm_le (siteNorm j A) (power q N)
  rw [normalized hq, mul_one] at h
  apply le_of_sq_le_sq _ (norm_nonneg _)
  refine le_trans ?_ (pow_le_pow_left₀ (norm_nonneg _) h 2)
  rw [fluctuations,norm_sub_sq_real,real_inner_smul_right,real_inner_comm,
    real_inner_eq_re_inner ℂ,mean,norm_smul,normalized hq,mul_one,Real.norm_eq_abs,sq_abs]
  unfold expect
  rw [show RCLike.re ⟪q,A q⟫ = ⟪q,A q⟫.re from rfl]
  nlinarith [sq_nonneg ⟪q,A q⟫.re]

theorem product {o : ι → Op (Row σ)} {q : Row σ}
    (hn : 0 < N) (ho : ∀ a, IsSelfAdjoint (o a)) (hq : ‖q‖ = 1) :
    delta (average o N) (fun a => expect (o a) q) (power q N) ≤
      (∑ a, ‖o a‖) / Real.sqrt N := by
  rw [delta,Finset.sum_div]
  refine Finset.sum_le_sum fun a _ => ?_
  have hp : (N : ℝ) ≠ 0 := by positivity
  have eq : err (average o N) (fun b => expect (o b) q) (power q N) a =
      (N : ℝ)⁻¹ • ∑ j : Fin N, fluctuations (o a) q j := by
    simp only [err, SpinRows.average, fluctuations, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,smul_sub,← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ hp]
    change (N : ℝ)⁻¹ • (∑ j : Fin N, site j (o a)) (power q N) - _ = _
    rw [evalSum]
  rw [eq]
  refine SpinLimit.initial hn _ _ (norm_nonneg _) (fun i j ne => ?_) (centeredNorm hq (o a))
  rw [real_inner_eq_re_inner ℂ,SpinRows.orthogonal hq (ho a) ne]
  rfl

end Gravity.SpinMoments
