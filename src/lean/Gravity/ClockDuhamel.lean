module
public import Gravity.SpinWave

/-! Single-frequency estimates used before Fourier integration in Appendix J.4.
All norms are operator norms except the Taylor estimate on a state vector. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockDuhamel

open Set SpinWave

theorem quadratic {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f g : ℝ → V} {t C : ℝ} (ht : 0 ≤ t) (d : ∀ s, HasDerivAt f (g s) s)
    (bound : ∀ s ∈ Ico 0 t, ‖g s‖ ≤ s*C) : ‖f t - f 0‖ ≤ t^2*C/2 := by
  have ode (s : ℝ) := (d s).sub_const (f 0)
  have rhs (s : ℝ) : HasDerivAt (fun r => r^2*C/2) (s*C) s := by
    convert (((hasDerivAt_id' s).pow 2).mul_const C).div_const 2 using 1
    ring
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun s _ => (ode s).continuousAt.continuousWithinAt)
    (fun s _ => (ode s).hasDerivWithinAt) (by simp) rhs bound (right_mem_Icc.mpr ht)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem contract {A : Op E} (ha : star A = -A) (t : ℝ) : ‖flow A t‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v => by rw [isometry ha, one_mul])

theorem back (A : Op E) (t s : ℝ) :
    HasDerivAt (fun r => flow A (t-r)) (-(flow A (t-s)*A)) s := by
  simpa [Function.comp_def] using (right A (t-s)).scomp s ((hasDerivAt_id' s).const_sub t)

theorem join (A : Op E) (t s : ℝ) : flow A (t-s) * flow A s = flow A t := by
  let +nondep : NormedAlgebra ℚ (Op E) := .restrictScalars ℚ ℝ (Op E)
  unfold flow
  rw [← NormedSpace.exp_add_of_commute ((Commute.refl A).smul_left (t-s) |>.smul_right s),
    ← add_smul, sub_add_cancel]

theorem drift (A B : Op E) (t s : ℝ) :
    HasDerivAt (fun r => flow A (t-r) * B * flow A r)
      (flow A (t-s) * (B*A - A*B) * flow A s) s := by
  have d := ((back A t s).mul_const B).mul (left A s)
  simpa only [Pi.mul_apply, neg_mul, neg_add_eq_sub, mul_sub, sub_mul, mul_assoc] using! d

omit [CompleteSpace E] in
theorem sandwich {A B : Op E} (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) (C : Op E) :
    ‖A * C * B‖ ≤ ‖C‖ := by
  apply (norm_mul_le _ _).trans
  apply (mul_le_of_le_one_right (norm_nonneg _) hb).trans
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ha)

theorem commute {A : Op E} (ha : star A = -A) (B : Op E) {t : ℝ} (ht : 0 ≤ t) :
    ‖flow A t * B - B * flow A t‖ ≤ t * ‖A*B - B*A‖ := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s (_ : s ∈ Icc 0 t) => (drift A B t s).hasDerivWithinAt)
    (fun s _ => sandwich (contract ha (t-s)) (contract ha s) (B*A-A*B)) t (right_mem_Icc.mpr ht)
  rw [norm_sub_rev, norm_sub_rev (B*A), mul_comm ‖A*B-B*A‖] at h
  simpa [show flow A 0 = 1 by simp [flow]] using h

/-- Error in moving the commutator insertion to the right endpoint. -/
theorem insertion {A : Op E} (ha : star A = -A) (B : Op E) {t : ℝ} (ht : 0 ≤ t) :
    let C := A*B - B*A
    ‖(flow A t * B - B * flow A t) - t • (flow A t * C)‖ ≤
      t^2*‖A*C - C*A‖/2 := by
  intro C
  let P := flow A t * C
  have d (s : ℝ) := ((drift A B t s).neg).sub ((hasDerivAt_id' s).smul_const P)
  have bound (s : ℝ) (hs : s ∈ Ico 0 t) :
      ‖-(flow A (t-s) * (B*A - A*B) * flow A s) - (1:ℝ) • P‖ ≤ s * ‖A*C-C*A‖ := by
    rw [one_smul, ← neg_mul, ← mul_neg, neg_sub]
    change ‖flow A (t-s) * C * flow A s - flow A t * C‖ ≤ _
    rw [← join A t s, mul_assoc, mul_assoc, ← mul_sub]
    apply (norm_mul_le _ _).trans
    apply (mul_le_of_le_one_left (norm_nonneg _) (contract ha _)).trans
    rw [norm_sub_rev]
    exact commute ha C hs.1
  have est := quadratic ht d bound
  simp only [Pi.sub_apply, Pi.neg_apply, sub_self, show flow A 0 = 1 by simp [flow], one_mul, mul_one, zero_smul,
    sub_zero, sub_neg_eq_add] at est
  change ‖_ - t • P‖ ≤ _
  rw [show flow A t * B - B * flow A t - t • P =
    -(B * flow A t) - t • P + flow A t * B by abel]
  exact est

theorem productDerivative (A B : Op E) (t s : ℝ) :
    HasDerivAt (fun r => flow (A+B) (t-r) * (flow A r * flow B r))
      (flow (A+B) (t-s) * (flow A s * B - B * flow A s) * flow B s) s := by
  have h := (back (A+B) t s).mul ((left A s).mul (left B s))
  convert h using 1
  simp only [Pi.mul_apply]
  noncomm_ring

theorem product {A B : Op E} (ha : star A = -A) (hb : star B = -B) {t : ℝ} (ht : 0 ≤ t) :
    ‖flow A t * flow B t - flow (A+B) t‖ ≤ t^2 * ‖A*B - B*A‖/2 := by
  have sum : star (A+B) = -(A+B) := by rw [star_add, ha, hb, neg_add]
  have h := quadratic ht (productDerivative A B t) (fun s hs =>
    (sandwich (contract sum (t-s)) (contract hb s) _).trans (commute ha B hs.1))
  simpa [show ∀ D : Op E, flow D 0 = 1 by intro D; simp [flow]] using h

/-- The remainder is controlled by two centered insertions on the
initial vector. No operator-norm smallness of the generator is needed. -/
theorem taylor {A : Op E} (ha : star A = -A) (v : E) :
    ‖flow A 1 v - v - A v‖ ≤ ‖A (A v)‖ / 2 := by
  have d (s : ℝ) := (evalDeriv (right A s) v).sub ((hasDerivAt_id' s).smul_const (A v))
  have b (s : ℝ) (hs : s ∈ Ico 0 1) : ‖(flow A s * A) v - (1:ℝ) • A v‖ ≤ s * ‖A (A v)‖ := by
    have r := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun t (_ : t ∈ Icc 0 s) => (evalDeriv (right A t) (A v)).hasDerivWithinAt)
      (C := ‖A (A v)‖) (fun t _ => (isometry ha t (A (A v))).le) s (right_mem_Icc.mpr hs.1)
    rw [one_smul, mul_comm s]
    simpa [show flow A 0 = 1 by simp [flow]] using r
  have h := quadratic zero_le_one d b
  rw [sub_right_comm]
  simpa [show flow A 0 = 1 by simp [flow]] using h

/-- Two skew Fourier generators. The first-order insertion is the
commutator C. All discarded terms are nested commutators or quadratic
in C, hence second order for the row Lie algebra. -/
theorem fourierPair {A B : Op E} (ha : star A = -A) (hb : star B = -B) :
    let C := A*B - B*A
    ‖flow A 1 * flow B 1 - flow B 1 * flow A 1 - flow (A+B) 1 * C‖ ≤
      ‖B*C-C*B‖/2 + ‖A*C-C*A‖ + ‖C‖^2 + ‖C‖^2/2 := by
  intro C
  let U := flow B 1
  let R := A*U - U*A
  let Z := flow (A+B) 1
  have hu : ‖U‖ ≤ 1 := contract hb _
  have first : ‖R - U*C‖ ≤ ‖B*C - C*B‖ / 2 := by
    have t := insertion hb A zero_le_one
    dsimp only at t
    rw [show B*A - A*B = -C by unfold C; abel, mul_neg, neg_mul, mul_neg, show -(B*C) - -(C*B) = -(B*C - C*B) by abel,
      norm_neg, one_smul, one_pow, one_mul] at t
    rw [← norm_neg, neg_sub, show U*C - R = U*A - A*U - -(U*C) by unfold R; abel]
    exact t
  have cr : ‖R‖ ≤ ‖C‖ := by
    have t := commute hb A zero_le_one
    rw [norm_sub_rev, norm_sub_rev (B*A), one_mul] at t
    exact t
  have prod : ‖flow A 1 * U - Z‖ ≤ ‖C‖ / 2 := by
    simpa only [one_pow, one_mul] using product ha hb zero_le_one
  have bound (s : ℝ) (hs : s ∈ Ico 0 1) :
      ‖flow A (1-s)*R*flow A s - Z*C‖ ≤
        ‖B*C-C*B‖/2 + ‖A*C-C*A‖ + ‖C‖^2 + ‖C‖^2/2 := by
    let W := flow A (1-s)
    let V := flow A s
    have hw : ‖W‖ ≤ 1 := contract ha _
    have hv : ‖V‖ ≤ 1 := contract ha _
    have hu' := (norm_mul_le W U).trans ((mul_le_of_le_one_left (norm_nonneg _) hw).trans hu)
    have move (D : Op E) : ‖D*V - V*D‖ ≤ ‖A*D-D*A‖ := by
      rw [norm_sub_rev]
      exact (commute ha D hs.1).trans (mul_le_of_le_one_left (norm_nonneg _) hs.2.le)
    have a := (sandwich hw hv (R-U*C)).trans first
    have b := (norm_mul_le (W*U) (C*V - V*C)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hu').trans (move C))
    have c : ‖W*(U*V-V*U)*C‖ ≤ ‖C‖^2 := by
      rw [pow_two]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
        ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hw).trans
          ((move U).trans cr))) (norm_nonneg _))
    have d : ‖(W*V*U-Z)*C‖ ≤ ‖C‖^2/2 := by
      rw [show W*V = flow A 1 from join A 1 s]
      apply (norm_mul_le _ _).trans
      convert mul_le_mul_of_nonneg_right prod (norm_nonneg C) using 1
      ring
    change ‖W*R*V - Z*C‖ ≤ _
    rw [show W*R*V - Z*C = W*(R-U*C)*V + W*U*(C*V-V*C) + W*(U*V-V*U)*C +
      (W*V*U-Z)*C by noncomm_ring]
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add a b)) c)) d)
  have d (s : ℝ) := ((drift A U 1 s).neg).sub ((hasDerivAt_id' s).smul_const (Z*C))
  have rev (W V : Op E) : -(W * (U*A - A*U) * V) = W * R * V := by
    rw [← neg_mul, ← mul_neg, neg_sub]
  simp only [rev, one_smul] at d
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun s _ => (d s).hasDerivWithinAt) bound
  simp only [Pi.sub_apply, Pi.neg_apply, sub_self, sub_zero, show flow A 0 = 1 by simp [flow],
    one_mul, mul_one, one_smul, zero_smul, sub_neg_eq_add] at h
  change ‖flow A 1 * U - U * flow A 1 - Z*C‖ ≤ _
  rw [show flow A 1 * U - U * flow A 1 - Z*C =
    -(U * flow A 1) - Z*C + flow A 1 * U by abel]
  exact h

variable {ι : Type} [Fintype ι]

def pairFreq (c : ι → ι → ι → ℝ) (ξ η : ι → ℝ) (b : ι) :=
  ∑ a, η a * coeff c ξ a b

omit [CompleteSpace E] in
theorem rowLie {O : ι → Op E} {c : ι → ι → ι → ℝ} {J : ℝ} (law : LieLaw O J c)
    (ξ η : ι → ℝ) : J • (wave O ξ * wave O η - wave O η * wave O ξ) =
      wave O (pairFreq c ξ η) := by
  have base (a : ι) : J • (wave O ξ * O a - O a * wave O ξ) = ∑ b, coeff c ξ a b • O b := by
    simpa [SpinWave.center, angle] using bracket law 0 ξ a
  have term (a : ι) :
      J • (wave O ξ * (η a • Complex.I • O a) - (η a • Complex.I • O a) * wave O ξ) =
        ∑ b, (η a * coeff c ξ a b) • Complex.I • O b := by
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, mul_smul_comm, smul_mul_assoc,
      ← smul_sub, smul_comm J, smul_comm J, base a, Finset.smul_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [mul_smul, smul_comm Complex.I]
  rw [show wave O η = ∑ a, η a • Complex.I • O a from rfl, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_sub_distrib, Finset.smul_sum]
  simp only [term]
  rw [Finset.sum_comm]
  simp only [wave, pairFreq, Finset.sum_smul]

omit [CompleteSpace E] in
theorem waveBound {O : ι → Op E} {L : ℝ} (op : ∀ a, ‖O a‖ ≤ L) (ξ : ι → ℝ) :
    ‖wave O ξ‖ ≤ SpinLimit.weight ξ * L := by
  rw [SpinLimit.weight, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [norm_smul, norm_smul, Complex.norm_I, one_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (op a) (abs_nonneg _)

/-- A J-independent polynomial bound after multiplying the commutator
error by J². The coefficient is computed from the same row Lie law. -/
theorem scaledPair {O : ι → Op E} {c : ι → ι → ι → ℝ} {J L : ℝ}
    (self : ∀ i, IsSelfAdjoint (O i)) (law : LieLaw O J c) (op : ∀ i, ‖O i‖ ≤ L)
    (ξ η : ι → ℝ) :
    let A := wave O ξ
    let B := wave O η
    let ν := pairFreq c ξ η
    J^2 * ‖flow A 1 * flow B 1 - flow B 1 * flow A 1 - flow (A+B) 1 * (A*B - B*A)‖ ≤
      SpinLimit.weight (pairFreq c η ν)*L/2 + SpinLimit.weight (pairFreq c ξ ν)*L +
        3/2 * (SpinLimit.weight ν * L)^2 := by
  intro A B ν
  let C := A*B - B*A
  have first : J • C = wave O ν := rowLie law ξ η
  have nested (w : ι → ℝ) :
      J^2 * ‖wave O w * C - C * wave O w‖ ≤ SpinLimit.weight (pairFreq c w ν) * L := by
    have t := waveBound op (pairFreq c w ν)
    rw [← rowLie law, ← first, mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_smul,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_self_nonneg J), ← pow_two] at t
    exact t
  have sec : J^2 * ‖C‖^2 ≤ (SpinLimit.weight ν * L)^2 := by
    have t := pow_le_pow_left₀ (norm_nonneg _) (waveBound op ν) 2
    rw [← first, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at t
    exact t
  have bound := fourierPair (skew self ξ) (skew self η)
  apply (mul_le_mul_of_nonneg_left bound (sq_nonneg J)).trans
  change J^2 * (‖B*C-C*B‖/2 + ‖A*C-C*A‖ + ‖C‖^2 + ‖C‖^2/2) ≤ _
  unfold A B
  linarith [nested ξ, nested η]

end Gravity.ClockDuhamel
