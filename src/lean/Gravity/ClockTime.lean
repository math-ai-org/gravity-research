module
public import Gravity.ClockHilbert
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.ODE.Gronwall

/-! Time estimates for Appendix J.4. A homogeneous energy estimate
propagates zeros both ways. A separate Sobolev estimate passes from the
integrated size of a pulse and its derivative to every observation time. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockTime

open Set Filter Topology MeasureTheory

theorem forward {s t C : ℝ} (le : s ≤ t) (E F : ℝ → ℝ)
    (d : ∀ r ∈ Icc s t, HasDerivAt E (F r) r)
    (bound : ∀ r ∈ Icc s t, |F r| ≤ C*|E r|) (init : E s = 0) : E t = 0 := by
  have c : ContinuousOn E (Icc s t) := fun r h => (d r h).continuousAt.continuousWithinAt
  have h := norm_le_gronwallBound_of_norm_deriv_right_le (δ := 0) (ε := 0) (K := C) c
    (fun r hr => (d r (Ico_subset_Icc_self hr)).hasDerivWithinAt) (by simp [init])
    (fun r hr => by simpa [Real.norm_eq_abs] using bound r (Ico_subset_Icc_self hr)) t
    (right_mem_Icc.mpr le)
  simpa [gronwallBound_ε0] using h

theorem propagate {a b s t C : ℝ} (E F : ℝ → ℝ)
    (d : ∀ r ∈ Icc a b, HasDerivAt E (F r) r)
    (bound : ∀ r ∈ Icc a b, |F r| ≤ C*|E r|)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (init : E s = 0) : E t = 0 := by
  rcases le_total s t with le | le
  · exact forward le E F (fun r hr => d r (Icc_subset_Icc hs.1 ht.2 hr))
      (fun r hr => bound r (Icc_subset_Icc hs.1 ht.2 hr)) init
  have rev (r : ℝ) (hr : r ∈ Icc (-s) (-t)) : -r ∈ Icc a b :=
    ⟨ht.1.trans (by linarith [hr.2]), le_trans (by linarith [hr.1]) hs.2⟩
  have v := forward (C := C) (neg_le_neg le) (fun r => E (-r)) (fun r => -F (-r))
    (fun r hr => by
      simpa [Function.comp_def] using
        (d (-r) (rev r hr)).comp r (hasDerivAt_id' r).neg)
    (fun r hr => by simpa using bound (-r) (rev r hr)) (by simpa using init)
  simpa using v

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def mass (q dq : ℝ → E) (r : ℝ) := ‖q r‖^2 + ‖dq r‖^2

/-- A bound independent of the state dimension and the test direction. -/
theorem sobolev {a b : ℝ} (hab : a < b) (q dq : ℝ → E)
    (d : ∀ t ∈ Icc a b, HasDerivAt q (dq t) t)
    (c : ContinuousOn dq (Icc a b)) {t : ℝ} (ht : t ∈ Icc a b) :
    ‖q t‖^2 ≤ (2 + 1/(b-a)) * ∫ r in a..b, mass q dq r := by
  let g := fun r => 2 * inner ℝ (q r) (dq r)
  let m := mass q dq
  let A := ∫ r in a..b, m r
  have cq : ContinuousOn q (Icc a b) := fun r hr => (d r hr).continuousAt.continuousWithinAt
  have im : IntervalIntegrable m volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab.le]
    exact (cq.norm.pow 2).add (c.norm.pow 2)
  have ig : IntervalIntegrable g volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab.le]
    exact continuousOn_const.mul (cq.inner c)
  have osc (s : ℝ) (hs : s ∈ Icc a b) : |‖q s‖^2 - ‖q a‖^2| ≤ A := by
    have sub : uIcc a s ⊆ uIcc a b := by
      rw [uIcc_of_le hs.1, uIcc_of_le hab.le]
      exact Icc_subset_Icc le_rfl hs.2
    have id := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => ‖q r‖^2)
      (f' := g) (fun r hr => (d r (by simpa [uIcc_of_le hab.le] using sub hr)).norm_sq)
      (ig.mono_set sub)
    have est (r : ℝ) : ‖g r‖ ≤ m r := by
      unfold g m mass
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      nlinarith [abs_real_inner_le_norm (q r) (dq r), sq_nonneg (‖q r‖ - ‖dq r‖)]
    rw [← id, ← Real.norm_eq_abs]
    exact (intervalIntegral.norm_integral_le_of_norm_le hs.1
      (Eventually.of_forall fun r _ => est r) (im.mono_set sub)).trans
      (intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
        (Eventually.of_forall fun r => (norm_nonneg _).trans (est r)) im)
  have point (s : ℝ) (hs : s ∈ Icc a b) : ‖q t‖^2 - 2*A ≤ m s := by
    have h := (abs_le.mp (osc t ht)).2
    have l := (abs_le.mp (osc s hs)).1
    unfold m mass
    linarith [sq_nonneg (‖dq s‖)]
  have avg : (b-a) * (‖q t‖^2 - 2*A) ≤ A := by
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using
      intervalIntegral.integral_mono_on hab.le intervalIntegrable_const im point
  have h := (le_div_iff₀ (sub_pos.mpr hab)).mpr
    (show (‖q t‖^2 - 2*A)*(b-a) ≤ A by rwa [mul_comm])
  change ‖q t‖^2 ≤ (2 + 1/(b-a)) * A
  rw [add_mul, div_mul_eq_mul_div, one_mul]
  linarith

section
variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {a b : ℝ}

/-- Pairing on the whole interval from a local energy estimate. E is the
energy of a transported variation in the initial coordinates. Identifying
its kernel and deriving its differential inequality are PDE inputs. -/
theorem pair (x : V) (J : (V →L[ℝ] ℝ) →ₗ[ℝ] V)
    (C : Icc a b → Y → V → ℝ) (L : Icc a b → V → Y →L[ℝ] ℝ)
    (A : Icc a b → Y → V → Y) (base : Icc a b → V → ℝ) (F : Icc a b → Y → V → ℝ → Y)
    (hF : ∀ t f z, HasDerivAt (F t f z) (A t f z) 0)
    (c : Icc a b → Y → V →L[ℝ] ℝ) (l : Icc a b → V →L[ℝ] Y →L[ℝ] ℝ)
    (hc : ∀ t f, HasFDerivAt (C t f) (c t f) x)
    (hl : ∀ t, HasFDerivAt (L t) (l t) x)
    (ha : ∀ t f, DifferentiableAt ℝ (A t f) x) (zero : ∀ t, L t x = 0)
    (cc : ∀ t f g, c t f (J (c t g)) = 0)
    (cl : ∀ t f g, c t f (J ((l t).flip g)) = 0)
    (lc : ∀ t f g, (l t).flip f (J (c t g)) = 0)
    (ll : ∀ t f g, (l t).flip f (J ((l t).flip g)) = 0)
    (energy rate : V → ℝ → ℝ) (k : ℝ)
    (kernel : ∀ v (t : Icc a b), energy v t = 0 ↔ ∀ f, c t f v = 0 ∧ (l t).flip f v = 0)
    (ode : ∀ v r, r ∈ Icc a b → HasDerivAt (energy v) (rate v r) r)
    (bound : ∀ v r, r ∈ Icc a b → |rate v r| ≤ k * |energy v r|)
    (s t : Icc a b) (y f u g : Y) :
    let d := fun r b' a' => c r b' +
      fderiv ℝ (fun z => deriv (fun h => base r z + h*C r a' z + L r z (F r a' z h)) 0) x
    d t y f (J (d s u g)) = 0 := by
  apply Equilibrium.jointClockPairing x J C L A base F hF c l hc hl ha zero cc cl lc ll
    _ s t y f u g
  intro p q v init
  exact (kernel v q).mp (propagate _ _ (ode v) (bound v) p.property q.property
    ((kernel v p).mpr init))
end

/-- Both time derivatives also pair to zero. Uniqueness of derivatives on
a nontrivial closed interval includes the two endpoints. -/
theorem derivatives {a b : ℝ} (hab : a < b) (x dx y dy : ℝ → E)
    (hx : ∀ s ∈ Icc a b, HasDerivAt x (dx s) s)
    (hy : ∀ t ∈ Icc a b, HasDerivAt y (dy t) t)
    (pairing : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, inner ℝ (x s) (y t) = 0)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    inner ℝ (dx s) (y t) = 0 ∧ inner ℝ (x s) (dy t) = 0 ∧ inner ℝ (dx s) (dy t) = 0 := by
  have van {g : ℝ → ℝ} {v r : ℝ} (hr : r ∈ Icc a b) (h : HasDerivAt g v r)
      (z : ∀ t ∈ Icc a b, g t = 0) : v = 0 := by
    have f : HasDerivWithinAt g 0 (Icc a b) r :=
      (hasDerivAt_const r (0 : ℝ)).hasDerivWithinAt.congr z (z r hr)
    rw [← h.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab r hr),
      f.derivWithin (uniqueDiffOn_Icc hab r hr)]
  have first (u : ℝ) (hu : u ∈ Icc a b) : inner ℝ (dx s) (y u) = 0 := by
    have h := (hx s hs).inner ℝ (hasDerivAt_const s (y u))
    simp only [inner_zero_right, zero_add] at h
    exact van hs h (fun r hr => pairing r hr u hu)
  have second (z : E) (h : ∀ r ∈ Icc a b, inner ℝ z (y r) = 0) :
      inner ℝ z (dy t) = 0 := by
    have j := (hasDerivAt_const t z).inner ℝ (hy t ht)
    simp only [inner_zero_left, add_zero] at j
    exact van ht j h
  exact ⟨first t ht, second _ (pairing s hs), second _ first⟩

end Gravity.ClockTime
