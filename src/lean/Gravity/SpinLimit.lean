module
public import Gravity.Base
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Fixed-resolution estimates in the realification of the state space.
The orbit equation below is for the exponential after removing the scalar
phase. Fourier inversion and the representation of the Heisenberg drift
by an ordered integral are inputs. -/
noncomputable section
@[expose] public section
namespace Gravity.SpinLimit
open Set MeasureTheory Filter

variable {E ι Ω : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype ι] [MeasurableSpace Ω]

/-- Centred single-row insertions into a product state are orthogonal.
Only that fact and the single-row bound enter the variance estimate. -/
theorem initial {N : ℕ} (hn : 0 < N) (y : Fin N → E) (A : ℝ) (ha : 0 ≤ A)
    (orth : ∀ i j, i ≠ j → inner ℝ (y i) (y j) = 0)
    (small : ∀ i, ‖y i‖ ≤ A) :
    ‖(N:ℝ)⁻¹ • ∑ i, y i‖ ≤ A / Real.sqrt N := by
  classical
  have hp : 0 < (N:ℝ) := by exact_mod_cast hn
  have sq : ‖∑ i, y i‖^2 ≤ (N:ℝ) * A^2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    calc
      _ ≤ ∑ _i : Fin N, A^2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [inner_sum, Finset.sum_eq_single i, real_inner_self_eq_norm_sq]
        · exact pow_le_pow_left₀ (norm_nonneg _) (small i) 2
        · exact fun j _ h => orth i j (Ne.symm h)
        · simp
      _ = _ := by simp
  have aux : ‖∑ i, y i‖ ≤ Real.sqrt N * A := by
    rw [← Real.sqrt_sq (norm_nonneg (∑ i, y i))]
    simpa only [Real.sqrt_mul hp.le, Real.sqrt_sq ha] using Real.sqrt_le_sqrt sq
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp)]
  refine (mul_le_mul_of_nonneg_left aux (by positivity : 0 ≤ (N:ℝ)⁻¹)).trans_eq ?_
  field_simp
  rw [Real.sq_sqrt hp.le]

/-- One Fourier direction. The complex structure multiplying the centred
vectors by i can be absorbed in f, since it is isometric. -/
structure Orbit (x : E) (f : ι → E) (ξ : ι → ℝ) where
  U : ℝ → E →ₗ[ℝ] E
  start : U 0 x = x
  iso : ∀ t y, ‖U t y‖ = ‖y‖
  ode : ∀ t, HasDerivAt (fun s => U s x) (U t (∑ i, ξ i • f i)) t

def weight (ξ : ι → ℝ) := ∑ i, |ξ i|

theorem phase {x : E} {f : ι → E} {ξ : ι → ℝ} (o : Orbit x f ξ)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖o.U t x - x‖ ≤ weight ξ * ‖f‖ * t := by
  have bound (s : ℝ) (_ : s ∈ Ico 0 t) :
      ‖o.U s (∑ i, ξ i • f i)‖ ≤ weight ξ * ‖f‖ := by
    rw [o.iso, weight, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm f i) (abs_nonneg _)
  have est := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s _ => (o.ode s).hasDerivWithinAt) bound t ⟨ht,le_rfl⟩
  simpa only [o.start, sub_zero] using est

/-- The ordered exponential insertion is bounded on the evolving state.
No operator-norm convergence of the empirical observables is assumed. -/
theorem insertion {x : E} {f : ι → E} {ξ : ι → ℝ} (o : Orbit x f ξ)
    (B : E →L[ℝ] E) (b L u : ℝ) (hu : u ∈ Icc 0 1)
    (op : ‖B‖ ≤ L) (scalar : |b| ≤ L) (one : ‖B x - b • x‖ ≤ ‖f‖) :
    ‖o.U (1-u) (B (o.U u x)) - b • x‖ ≤ (1+L*weight ξ)*‖f‖ := by
  have hu' := sub_nonneg.mpr hu.2
  have pos := (norm_nonneg B).trans op
  have right : ‖B (o.U u x - x)‖ ≤ L * (weight ξ * ‖f‖ * u) :=
    (B.le_of_opNorm_le op _).trans (mul_le_mul_of_nonneg_left (phase o hu.1) pos)
  have left : ‖b • (o.U (1-u) x - x)‖ ≤ L * (weight ξ * ‖f‖ * (1-u)) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul scalar (phase o hu') (norm_nonneg _) pos
  have eq : o.U (1-u) (B (o.U u x)) - b • x =
      o.U (1-u) (B (o.U u x - x)) + o.U (1-u) (B x - b • x) +
      b • (o.U (1-u) x - x) := by
    rw [map_sub, map_sub, map_sub, map_smul, smul_sub]
    abel
  rw [eq]
  refine (norm_add_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
  rw [o.iso, o.iso]
  linarith only [right,left,one]

/-- The integration variable can include the coordinate indices, frequency
and Duhamel parameter. The scalar phases and complex weights are represented
by real linear maps C. -/
structure Drift (μ : Measure Ω) (f : ι → E) (d : E) (K : ℝ) where
  x : E
  ξ : Ω → ι → ℝ
  o : ∀ w, Orbit x f (ξ w)
  B : Ω → E →L[ℝ] E
  C : Ω → E →L[ℝ] E
  b : Ω → ℝ
  L : ℝ
  u : Ω → ℝ
  time : ∀ w, u w ∈ Icc 0 1
  op : ∀ w, ‖B w‖ ≤ L
  scalar : ∀ w, |b w| ≤ L
  one : ∀ w, ‖B w x - b w • x‖ ≤ ‖f‖
  drift : d = ∫ w, C w ((o w).U (1-u w) (B w ((o w).U (u w) x)) - b w • x) ∂μ
  finite : Integrable (fun w => ‖C w‖ * (1+L*weight (ξ w))) μ
  cost : (∫ w, ‖C w‖ * (1+L*weight (ξ w)) ∂μ) ≤ K

theorem derivative {μ : Measure Ω} {f : ι → E} {d : E} {K : ℝ}
    (p : Drift μ f d K) : ‖d‖ ≤ K * ‖f‖ := by
  rw [p.drift]
  refine (norm_integral_le_of_norm_le (p.finite.mul_const ‖f‖) ?_).trans ?_
  · filter_upwards with w
    rw [mul_assoc]
    exact ((p.C w).le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (insertion (p.o w) _ _ _ _ (p.time w) (p.op w) (p.scalar w) (p.one w))
      (norm_nonneg _))
  · rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right p.cost (norm_nonneg _)

/-- Use the opposite signed generator for the backward interval.
The constant K uses the finite maximum norm, not a dimension-free norm. -/
theorem propagate {μ : Measure Ω} {N : ℕ} (hn : 0 < N)
    (y : ι → Fin N → E) (F G : ℝ → ι → E) (A K T : ℝ)
    (ha : 0 ≤ A) (hk : 0 ≤ K)
    (orth : ∀ i j k, j ≠ k → inner ℝ (y i j) (y i k) = 0)
    (small : ∀ i j, ‖y i j‖ ≤ A)
    (init : ∀ i, F 0 i = (N:ℝ)⁻¹ • ∑ j, y i j)
    (ode : ∀ t ∈ Icc 0 T, HasDerivAt F (G t) t)
    (rep : ∀ t ∈ Ico 0 T, ∀ i, Drift μ (F t) (G t i) K)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    ‖F t‖ ≤ A * Real.exp (K*T) / Real.sqrt N := by
  have h0 : ‖F 0‖ ≤ A / Real.sqrt N := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    rw [init]
    exact initial hn _ A ha (orth i) (small i)
  have cont : ContinuousOn F (Icc 0 T) :=
    fun s h => (ode s h).continuousAt.continuousWithinAt
  have bound (s : ℝ) (h : s ∈ Ico 0 T) : ‖G s‖ ≤ K*‖F s‖ + 0 := by
    rw [add_zero]
    exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => derivative (rep s h i)
  have est := norm_le_gronwallBound_of_norm_deriv_right_le cont
    (fun s h => (ode s (Ico_subset_Icc_self h)).hasDerivWithinAt) h0 bound t ht
  rw [gronwallBound_ε0, sub_zero] at est
  refine est.trans ?_
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hk)) ha) (by positivity)

theorem rateLimit (A K T : ℝ) :
    Tendsto (fun N : ℕ => A * Real.exp (K*T) / Real.sqrt N) atTop (nhds 0) :=
  (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop _

/-- Fourier representation of the centred decoded observable.
The first absolute moment of the symbol is sufficient here. -/
structure Read (μ : Measure Ω) (f : ι → E) (z : E) (L : ℝ) where
  x : E
  ξ : Ω → ι → ℝ
  o : ∀ w, Orbit x f (ξ w)
  C : Ω → E →L[ℝ] E
  value : z = ∫ w, C w ((o w).U 1 x - x) ∂μ
  finite : Integrable (fun w => ‖C w‖ * weight (ξ w)) μ
  cost : (∫ w, ‖C w‖ * weight (ξ w) ∂μ) ≤ L

theorem decode {μ : Measure Ω} {f : ι → E} {z : E} {L : ℝ}
    (p : Read μ f z L) : ‖z‖ ≤ L * ‖f‖ := by
  rw [p.value]
  refine (norm_integral_le_of_norm_le (p.finite.mul_const ‖f‖) ?_).trans ?_
  · filter_upwards with w
    rw [mul_assoc]
    have he := phase (p.o w) (by norm_num : (0:ℝ) ≤ 1)
    rw [mul_one] at he
    exact ((p.C w).le_opNorm _).trans (mul_le_mul_of_nonneg_left he (norm_nonneg _))
  · rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right p.cost (norm_nonneg _)

/-- State error for a single output, conditional on the two Fourier
representations. N is the total number of independently prepared rows. -/
theorem observable {Ω' : Type} [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
    {N : ℕ} (hn : 0 < N) (y : ι → Fin N → E) (F G : ℝ → ι → E) (A K T L : ℝ)
    (ha : 0 ≤ A) (hk : 0 ≤ K) (hl : 0 ≤ L)
    (orth : ∀ i j k, j ≠ k → inner ℝ (y i j) (y i k) = 0)
    (small : ∀ i j, ‖y i j‖ ≤ A)
    (init : ∀ i, F 0 i = (N:ℝ)⁻¹ • ∑ j, y i j)
    (ode : ∀ t ∈ Icc 0 T, HasDerivAt F (G t) t)
    (rep : ∀ t ∈ Ico 0 T, ∀ i, Drift μ (F t) (G t i) K)
    (t : ℝ) (ht : t ∈ Icc 0 T) (z : E) (out : Read ν (F t) z L) :
    ‖z‖ ≤ (L*A) * Real.exp (K*T) / Real.sqrt N := by
  refine (decode out).trans ((mul_le_mul_of_nonneg_left
    (propagate hn y F G A K T ha hk orth small init ode rep t ht) hl).trans_eq ?_)
  ring

end Gravity.SpinLimit
