module
public import Gravity.SpinDynamics
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Differentiated filtered flow in Appendix B. E can include the direct
sum over all spatial derivatives. D need only be defined on the smooth
arguments in the integration by parts identity. -/
noncomputable section
@[expose] public section
namespace Gravity.SpatialEnergy
open Set MeasureTheory
open scoped RealInnerProductSpace
variable {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

abbrev Op (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] := E →L[ℝ] E
def Sym (S : Op E) := ∀ u v, ⟪S u,v⟫ = ⟪u,S v⟫

/-- A translation representation of the filter. The first moment of
the kernel costs c/M and the derivative kernel costs d M. -/
structure Kernel (E Ω : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace Ω] (μ : Measure Ω) (P : Op E) (D : E → E) (c d M : ℝ) where
  U : Ω → E → E
  k : Ω → ℝ
  dk : Ω → ℝ
  distance : Ω → ℝ
  iso : ∀ w u, ‖U w u‖ = ‖u‖
  filter : ∀ u, P u = ∫ w, k w • U w u ∂μ
  deriv : ∀ u, D (P u) = ∫ w, dk w • U w u ∂μ
  finite : ∀ u, Integrable (fun w => k w • U w u) μ
  moment : Integrable (fun w => |k w| * distance w) μ
  gradient : Integrable (fun w => |dk w|) μ
  first : (∫ w, |k w| * distance w ∂μ) ≤ c/M
  total : (∫ w, |dk w| ∂μ) ≤ d*M

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {P S : Op E} {D : E → E}
  {c d M : ℝ}

theorem commutator [CompleteSpace E] (K : Kernel E Ω μ P D c d M)
    (lip : ∀ w v, ‖K.U w (S v) - S (K.U w v)‖ ≤ K.distance w * ‖v‖) (u : E) :
    ‖P (S u) - S (P u)‖ ≤ c/M * ‖u‖ := by
  rw [K.filter, K.filter, ← S.integral_comp_comm (K.finite u),
    ← integral_sub (K.finite (S u)) (S.integrable_comp (K.finite u))]
  refine (norm_integral_le_of_norm_le (K.moment.mul_const ‖u‖) ?_).trans ?_
  · filter_upwards with w
    rw [map_smul, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (lip w u) (abs_nonneg _)
  · rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right K.first (norm_nonneg _)

theorem filteredGradient (K : Kernel E Ω μ P D c d M) (u : E) :
    ‖D (P u)‖ ≤ d*M * ‖u‖ := by
  rw [K.deriv]
  refine (norm_integral_le_of_norm_le (K.gradient.mul_const ‖u‖) ?_).trans ?_
  · filter_upwards with w
    rw [norm_smul, Real.norm_eq_abs, K.iso]
  · rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right K.total (norm_nonneg _)

/-- The factor of two in the energy derivative is essential. -/
theorem byParts (B : Op E) (w : E) (sym : Sym B)
    (ibp : ⟪D w,B w⟫ = -⟪w,D (B w)⟫) :
    2 * ⟪D w,B w⟫ = ⟪w,B (D w) - D (B w)⟫ := by
  rw [inner_sub_right, ← sym w (D w), real_inner_comm (D w) (B w)]
  linarith

theorem principal (A : Op E) (u : E) {B : ℝ} (hm : 0 < M) (hb : 0 ≤ B)
    (filter : Sym P) (contract : ‖P u‖ ≤ ‖u‖) (sym : Sym S) (sa : Sym (S*A))
    (op : ‖A‖ ≤ B) (ibp : ⟪D (P u),(S*A) (P u)⟫ = -⟪P u,D ((S*A) (P u))⟫)
    (space : ‖(S*A) (D (P u)) - D ((S*A) (P u))‖ ≤ B * ‖P u‖)
    (comm : ‖P (S u) - S (P u)‖ ≤ c/M * ‖u‖)
    (grad : ‖D (P u)‖ ≤ d*M * ‖u‖) :
    |2 * ⟪P (A (D (P u))),S u⟫| ≤ (B + 2*B*c*d)*‖u‖^2 := by
  let w := P u
  let a := A (D w)
  have main : |2 * ⟪a,S w⟫| ≤ B*‖u‖^2 := by
    have e : ⟪a,S w⟫ = ⟪D w,(S*A) w⟫ := by
      rw [← sym, ← sa]
      rfl
    rw [e, byParts _ _ sa ibp]
    refine (abs_real_inner_le_norm _ _).trans ?_
    refine (mul_le_mul_of_nonneg_left space (norm_nonneg _)).trans ?_
    rw [← mul_assoc, mul_comm ‖w‖, mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) contract 2) hb
  have rem : |⟪a,P (S u) - S w⟫| ≤ B*c*d*‖u‖^2 := by
    have x : ‖a‖ ≤ B * (d*M*‖u‖) :=
      (A.le_of_opNorm_le op _).trans (mul_le_mul_of_nonneg_left grad hb)
    refine (abs_real_inner_le_norm _ _).trans ((mul_le_mul x comm
      (norm_nonneg _) ((norm_nonneg _).trans x)).trans_eq ?_)
    field_simp
  rw [filter]
  have e : ⟪a,P (S u)⟫ = ⟪a,S w⟫ + ⟪a,P (S u) - S w⟫ := by
    rw [inner_sub_right]; ring
  change |2 * ⟪a,P (S u)⟫| ≤ _
  rw [e, mul_add]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul (2 : ℝ) ⟪a,P (S u) - S w⟫, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith

def energy (S : Op E) (v : E) := ⟪v, S v⟫

def changeRate (S R : Op E) (v w : E) := 2 * ⟪w, S v⟫ + ⟪v, R v⟫

theorem differentiate {U : ℝ → E} {A : ℝ → Op E} {t : ℝ} {w : E} {R : Op E}
    (du : HasDerivAt U w t) (ds : HasDerivAt A R t) (sym : Sym (A t)) :
    HasDerivAt (fun s => energy (A s) (U s)) (changeRate (A t) R (U t) w) t := by
  have hd := HasDerivAt.inner ℝ du (ds.clm_apply du)
  rw [inner_add_right, ← sym (U t) w, real_inner_comm w (A t (U t)),
    show ∀ a b : ℝ, a + b + b = 2 * b + a by intros; ring] at hd
  exact hd

theorem remainder {R : Op E} {B δ : ℝ} (u r : E) (s : ‖S‖ ≤ B)
    (ds : ‖R‖ ≤ B) (hr : ‖r‖ ≤ B*‖u‖ + δ) :
    |2 * ⟪r, S u⟫ + ⟪u, R u⟫| ≤ (3*B^2+B)*‖u‖^2 + δ^2 := by
  have a := (abs_real_inner_le_norm r (S u)).trans
    (mul_le_mul hr (S.le_of_opNorm_le s _) (norm_nonneg _) ((norm_nonneg _).trans hr))
  have b := (abs_real_inner_le_norm u (R u)).trans
    (mul_le_mul_of_nonneg_left (R.le_of_opNorm_le ds _) (norm_nonneg _))
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [a, b, sq_nonneg (B*‖u‖ - δ)]

def exponent (ι : Type) [Fintype ι] (B c d : ℝ) :=
  (Fintype.card ι : ℝ) * (B + 2*B*c*d) + (3*B^2+B)

/-- The hypotheses below are local operator, kernel, and coefficient
estimates on the error equation. They do not include an energy inequality. -/
structure Slice (ι Ω : Type) [Fintype ι] [MeasurableSpace Ω] (μ : Measure Ω)
    (P S R : Op E) (u w : E) (B c d M δ : ℝ) where
  A : ι → Op E
  D : ι → E → E
  r : E
  kernel : ∀ i, Kernel E Ω μ P (D i) c d M
  lip : ∀ i y v, ‖(kernel i).U y (S v) - S ((kernel i).U y v)‖ ≤ (kernel i).distance y * ‖v‖
  filter : Sym P
  contract : ‖P u‖ ≤ ‖u‖
  sym : Sym S
  coercive : ‖u‖^2 ≤ energy S u
  bounded : ‖S‖ ≤ B
  time : ‖R‖ ≤ B
  coeff : ∀ i, ‖A i‖ ≤ B
  principalSym : ∀ i, Sym (S * A i)
  ibp : ∀ i, ⟪D i (P u),(S * A i) (P u)⟫ = -⟪P u,D i ((S * A i) (P u))⟫
  space : ∀ i, ‖(S * A i) (D i (P u)) - D i ((S * A i) (P u))‖ ≤ B * ‖P u‖
  lower : ‖r‖ ≤ B*‖u‖ + δ
  equation : w = (∑ i, P (A i (D i (P u)))) + r

structure Principal (ι : Type) [Fintype ι]
    (P S R : Op E) (u w : E) (B c d M δ : ℝ) where
  A : ι → Op E
  D : ι → E → E
  r : E
  comm : ∀ _ : ι, ‖P (S u) - S (P u)‖ ≤ c/M * ‖u‖
  grad : ∀ i, ‖D i (P u)‖ ≤ d*M * ‖u‖
  filter : Sym P
  contract : ‖P u‖ ≤ ‖u‖
  sym : Sym S
  coercive : ‖u‖^2 ≤ energy S u
  bounded : ‖S‖ ≤ B
  time : ‖R‖ ≤ B
  coeff : ∀ i, ‖A i‖ ≤ B
  principalSym : ∀ i, Sym (S * A i)
  ibp : ∀ i, ⟪D i (P u),(S * A i) (P u)⟫ = -⟪P u,D i ((S * A i) (P u))⟫
  space : ∀ i, ‖(S * A i) (D i (P u)) - D i ((S * A i) (P u))‖ ≤ B * ‖P u‖
  lower : ‖r‖ ≤ B*‖u‖ + δ
  equation : w = (∑ i, P (A i (D i (P u)))) + r

theorem principalRate {B δ : ℝ} {u w : E} {R : Op E}
    (hm : 0 < M) (hb : 0 ≤ B) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (s : Principal ι P S R u w B c d M δ) :
    |changeRate S R u w| ≤ exponent ι B c d * energy S u + δ^2 := by
  have h (i : ι) := principal (s.A i) u hm hb s.filter s.contract s.sym
    (s.principalSym i) (s.coeff i) (s.ibp i) (s.space i)
    (s.comm i) (s.grad i)
  have lead := (Finset.abs_sum_le_sum_abs _ Finset.univ).trans (Finset.sum_le_sum (fun i _ => h i))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at lead
  have low := remainder u s.r s.bounded s.time s.lower
  rw [changeRate, s.equation, inner_add_left, sum_inner, mul_add, add_assoc, Finset.mul_sum]
  refine (abs_add_le _ _).trans ((add_le_add lead low).trans ?_)
  have hE := mul_le_mul_of_nonneg_left s.coercive
    (show 0 ≤ exponent ι B c d by unfold exponent; positivity)
  unfold exponent at *
  linarith

theorem rate [CompleteSpace E] {B δ : ℝ} {u w : E} {R : Op E}
    (hm : 0 < M) (hb : 0 ≤ B) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (s : Slice ι Ω μ P S R u w B c d M δ) :
    |changeRate S R u w| ≤ exponent ι B c d * energy S u + δ^2 := by
  exact principalRate hm hb hc hd (P := P) (ι := ι) {
    A := s.A, D := s.D, r := s.r, filter := s.filter, contract := s.contract,
    sym := s.sym, coercive := s.coercive, bounded := s.bounded, time := s.time,
    coeff := s.coeff, principalSym := s.principalSym, ibp := s.ibp, space := s.space,
    lower := s.lower, equation := s.equation,
    comm := fun i => commutator (s.kernel i) (s.lip i) u,
    grad := fun i => filteredGradient (s.kernel i) u }

/-- A pointwise coefficient need not preserve the range of the gradient.
Only the quadratic form and its time derivative are pulled back. -/
inductive Witness (ι Ω : Type) [Fintype ι] [MeasurableSpace Ω] (μ : Measure Ω)
    (P S R : Op E) (u w : E) (B c d M δ : ℝ) : Type 1 where
  | kernel (data : Slice ι Ω μ P S R u w B c d M δ)
  | ambient {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
      (J : E →L[ℝ] G) (F A T : Op G)
      (iso : ∀ x, ‖J x‖ = ‖x‖) (commute : ∀ x, J (P x) = F (J x))
      (pull : ∀ x y, ⟪x,S y⟫ = ⟪J x,A (J y)⟫)
      (time : ∀ x y, ⟪x,R y⟫ = ⟪J x,T (J y)⟫)
      (data : Principal ι F A T (J u) (J w) B c d M δ)

theorem estimate [CompleteSpace E] {B δ : ℝ} {u w : E} {R : Op E}
    (hm : 0 < M) (hb : 0 ≤ B) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (e : Witness ι Ω μ P S R u w B c d M δ) :
    Sym S ∧ ‖u‖^2 ≤ energy S u ∧
    |changeRate S R u w| ≤ exponent ι B c d * energy S u + δ^2 := by
  cases e with
  | kernel s => exact ⟨s.sym,s.coercive,rate hm hb hc hd s⟩
  | ambient J F A T iso _ pull time s =>
    refine ⟨fun x y => ?_,?_,?_⟩
    · rw [real_inner_comm,pull,pull,← s.sym,real_inner_comm]
    · rw [energy,pull,← iso u]
      exact s.coercive
    · rw [changeRate,pull,time,energy,pull]
      exact principalRate hm hb hc hd s

theorem uniformWitness [CompleteSpace E] {B δ : ℝ} {T : Slab}
    {U W : ℝ → E} {A R : ℝ → Op E}
    (hm : 0 < M) (hb : 0 ≤ B) (hc : 0 ≤ c) (hd : 0 ≤ d) (hδ : 0 ≤ δ)
    (initial : energy (A 0) (U 0) ≤ δ^2)
    (du : ∀ t, t ∈ T.closed → HasDerivAt U (W t) t)
    (ds : ∀ t, t ∈ T.closed → HasDerivAt A (R t) t)
    (flow : ∀ t, t ∈ T.closed → Witness ι Ω μ P (A t) (R t) (U t) (W t) B c d M δ)
    (t : ℝ) (ht : t ∈ T.closed) :
    ‖U t‖ ≤ δ * Real.sqrt (2 * Real.exp ((exponent ι B c d + 1)*T.radius)) := by
  let F := fun s => energy (A s) (U s) + δ^2
  let G := fun s => changeRate (A s) (R s) (U s) (W s)
  let K := exponent ι B c d
  have hk : 0 ≤ K := by unfold K exponent; positivity
  have bounds (s : ℝ) (hs : s ∈ T.closed) := estimate hm hb hc hd (flow s hs)
  have pos (s : ℝ) (hs : s ∈ T.closed) : 0 ≤ energy (A s) (U s) :=
    (sq_nonneg _).trans (bounds s hs).2.1
  have val (s : ℝ) (hs : s ∈ T.closed) : ‖F s‖ = energy (A s) (U s) + δ^2 :=
    Real.norm_of_nonneg (add_nonneg (pos s hs) (sq_nonneg _))
  have cmp := SpinDynamics.both (F := F) (G := G) (K := K+1) (by positivity)
    (fun s hs => (differentiate (du s hs) (ds s hs) (bounds s hs).1).add_const _)
    (fun s hs => by
      rw [val s hs, Real.norm_eq_abs]
      refine (bounds s hs).2.2.trans ?_
      change K * _ + _ ≤ _
      linarith [pos s hs, mul_nonneg hk (sq_nonneg δ)]) t ht
  rw [val t ht, val 0 T.zero] at cmp
  have est : ‖U t‖^2 ≤ δ^2 * (2 * Real.exp ((K+1)*T.radius)) := by
    linarith [(bounds t ht).2.1, sq_nonneg δ,
      mul_le_mul_of_nonneg_right initial (Real.exp_pos ((K+1)*T.radius)).le]
  simpa only [Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hδ, Real.sqrt_sq (norm_nonneg _)]
    using Real.sqrt_le_sqrt est

theorem uniform [CompleteSpace E] {B δ : ℝ} {T : Slab}
    {U W : ℝ → E} {A R : ℝ → Op E}
    (hm : 0 < M) (hb : 0 ≤ B) (hc : 0 ≤ c) (hd : 0 ≤ d) (hδ : 0 ≤ δ)
    (initial : energy (A 0) (U 0) ≤ δ^2)
    (du : ∀ t, t ∈ T.closed → HasDerivAt U (W t) t)
    (ds : ∀ t, t ∈ T.closed → HasDerivAt A (R t) t)
    (flow : ∀ t, t ∈ T.closed → Slice ι Ω μ P (A t) (R t) (U t) (W t) B c d M δ)
    (t : ℝ) (ht : t ∈ T.closed) :
    ‖U t‖ ≤ δ * Real.sqrt (2 * Real.exp ((exponent ι B c d + 1)*T.radius)) := by
  exact uniformWitness hm hb hc hd hδ initial du ds
    (fun s hs => .kernel (flow s hs)) t ht

/-- Write a periodized convolution using the unscaled kernel on the
covering space. U y translates by y/M. The distance bound is measured
before rescaling. -/
def rescaled (μ : Measure Ω) (P : Op E) (D : E → E) (U : Ω → E → E)
    (k dk ρ : Ω → ℝ) (hm : 0 < M)
    (iso : ∀ w u, ‖U w u‖ = ‖u‖)
    (filter : ∀ u, P u = ∫ w, k w • U w u ∂μ)
    (deriv : ∀ u, D (P u) = ∫ w, (dk w*M) • U w u ∂μ)
    (finite : ∀ u, Integrable (fun w => k w • U w u) μ)
    (moment : Integrable (fun w => |k w| * ρ w) μ)
    (gradient : Integrable (fun w => |dk w|) μ) :
    Kernel E Ω μ P D (∫ w, |k w| * ρ w ∂μ) (∫ w, |dk w| ∂μ) M where
  U := U
  k := k
  dk w := dk w*M
  distance w := ρ w/M
  iso := iso
  filter := filter
  deriv := deriv
  finite := finite
  moment := by simpa only [mul_div_assoc] using moment.div_const M
  gradient := by simpa only [abs_mul, abs_of_pos hm] using gradient.mul_const M
  first := by simp only [← mul_div_assoc, integral_div]; exact le_rfl
  total := by simp only [abs_mul, abs_of_pos hm, integral_mul_const]; exact le_rfl

/-- The normalized sum of squared errors of a Fourier multiplier that
equals one through radius M. The upper bound uses m extra derivatives. -/
theorem tail {α : Type} (a χ ω : α → ℝ) {m : ℕ} (hm : 0 < M)
    (pos : ∀ j, 0 ≤ a j) (rad : ∀ j, 0 ≤ ω j)
    (pass : ∀ j, ω j ≤ M → χ j = 1) (cut : ∀ j, χ j ∈ Icc (0:ℝ) 1)
    (smooth : Summable (fun j => ω j^(2*m) * a j)) :
    (∑' j, (1-χ j)^2 * a j) ≤ (∑' j, ω j^(2*m) * a j) / M^(2*m) := by
  have h (j : α) : (1-χ j)^2 * a j ≤ ω j^(2*m)*a j / M^(2*m) := by
    by_cases hj : ω j ≤ M
    · rw [pass j hj, sub_self, zero_pow (by decide : (2:ℕ) ≠ 0), zero_mul]
      have := rad j
      have := pos j
      positivity
    have hx : (1-χ j)^2 ≤ 1 := by nlinarith [(cut j).1, (cut j).2]
    apply (le_div_iff₀ (by positivity : 0 < M^(2*m))).mpr
    calc
      _ ≤ 1 * a j * ω j^(2*m) := mul_le_mul (mul_le_mul_of_nonneg_right hx (pos j))
        (pow_le_pow_left₀ hm.le (le_of_not_ge hj) _) (by positivity) (by simpa using pos j)
      _ = _ := by ring
  have sum := smooth.div_const (M^(2*m))
  rw [← tsum_div_const]
  exact (Summable.of_nonneg_of_le (fun j => mul_nonneg (sq_nonneg _) (pos j)) h sum).tsum_le_tsum h sum

end Gravity.SpatialEnergy
