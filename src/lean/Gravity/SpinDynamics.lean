module
public import Gravity.Slab
public import Gravity.SpinFourier

/-! Exact evolution of the finite operator. The comparison equation is
specified by the derivative of the same Schwartz symbol. -/
noncomputable section
@[expose] public section
namespace Gravity.SpinDynamics
open SpinWave SpinFourier Set Filter
open scoped ComplexConjugate

variable {ι E : Type} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem cancel (D : Op E) (t : ℝ) (v : E) : flow D (-t) (flow D t v) = v := by
  have h (s : ℝ) : HasDerivAt (fun r => flow D (-r) (flow D r v)) 0 s := by
    simpa using conjugate D 1 0 s v
  have eq := is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt)
    (fun s => (h s).deriv) t 0
  simpa [show flow D 0 = 1 by simp [flow]] using eq

def deviation (O : ι → Op E) (D : Op E) (v : E) (x : ℝ → ι → ℝ) (t : ℝ) (a : ι) :=
  flow D (-t) (O a (flow D t v)) - x t a • v

def velocity (O : ι → Op E) (D : Op E) (v : E) (x' : ι → ℝ) (t : ℝ) (a : ι) :=
  flow D (-t) ((O a * D - D * O a) (flow D t v)) - x' a • v

omit [Fintype ι] in
theorem derivative (O : ι → Op E) (D : Op E) (v : E)
    {x : ℝ → ι → ℝ} {x' : ι → ℝ} {t : ℝ}
    (hx : ∀ a, HasDerivAt (fun s => x s a) (x' a) t) :
    HasDerivAt (deviation O D v x) (velocity O D v x' t) t := by
  apply hasDerivAt_pi.mpr
  intro a
  simpa only [deviation, velocity, zero_sub] using!
    (conjugate D (O a) 0 t v).sub ((hx a).smul_const v)

theorem transport (D : Op E) (hd : star D = -D) (v w : E) (r t : ℝ) :
    ‖flow D (-t) w - r • v‖ = ‖w - r • flow D t v‖ := by
  conv => rhs; rw [← isometry hd (-t)]
  rw [map_sub, show flow D (-t) (r • flow D t v) = r • flow D (-t) (flow D t v) from
    map_smul ((flow D (-t)).restrictScalars ℝ) _ _, cancel]

theorem deviationNorm (O : ι → Op E) (D : Op E) (hd : star D = -D) (v : E)
    (x : ℝ → ι → ℝ) (t : ℝ) :
    ‖deviation O D v x t‖ = ‖err O (x t) (flow D t v)‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro a
    rw [deviation, transport D hd]
    exact norm_le_pi_norm (err O (x t) (flow D t v)) a
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro a
    rw [err, ← transport D hd]
    exact norm_le_pi_norm (deviation O D v x t) a

theorem forward {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F G : ℝ → V} {K T : ℝ} (hk : 0 ≤ K)
    (ode : ∀ s ∈ Icc 0 T, HasDerivAt F (G s) s)
    (bound : ∀ s ∈ Icc 0 T, ‖G s‖ ≤ K * ‖F s‖)
    (t : ℝ) (ht : t ∈ Icc 0 T) : ‖F t‖ ≤ ‖F 0‖ * Real.exp (K*T) := by
  have cont : ContinuousOn F (Icc 0 T) :=
    fun s h => (ode s h).continuousAt.continuousWithinAt
  have est := norm_le_gronwallBound_of_norm_deriv_right_le cont
    (fun s h => (ode s (Ico_subset_Icc_self h)).hasDerivWithinAt)
    (le_refl ‖F 0‖) (K := K) (ε := 0)
    (fun s h => by rw [add_zero]; exact bound s (Ico_subset_Icc_self h)) t ht
  rw [gronwallBound_ε0, sub_zero] at est
  exact est.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hk)) (norm_nonneg _))

theorem both {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F G : ℝ → V} {K : ℝ} {T : Slab} (hk : 0 ≤ K)
    (ode : ∀ s, s ∈ T.closed → HasDerivAt F (G s) s)
    (bound : ∀ s, s ∈ T.closed → ‖G s‖ ≤ K * ‖F s‖)
    (t : ℝ) (ht : t ∈ T.closed) : ‖F t‖ ≤ ‖F 0‖ * Real.exp (K*T.radius) := by
  rcases le_total 0 t with h | h
  · have sub (s : ℝ) (hs : s ∈ Icc 0 t) : s ∈ T.closed :=
      ⟨T.left.trans hs.1,hs.2.trans ht.2⟩
    have q := forward hk (fun s hs => ode s (sub s hs))
      (fun s hs => bound s (sub s hs)) t ⟨h,le_rfl⟩
    exact q.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (ht.2.trans (le_max_right _ _)) hk)) (norm_nonneg _))
  have hy (s : ℝ) (hs : s ∈ Icc 0 (-t)) : -s ∈ T.closed :=
    ⟨ht.1.trans (le_neg.mpr hs.2),(neg_nonpos.mpr hs.1).trans T.right⟩
  have e := forward (F := fun s => F (-s)) (G := fun s => -G (-s)) hk
    (fun s hs => by
      simpa [Function.comp_def] using (ode _ (hy s hs)).scomp s (hasDerivAt_id' s).neg)
    (fun s hs => by rw [norm_neg]; exact bound _ (hy s hs))
    (-t) ⟨neg_nonneg.mpr h,le_rfl⟩
  simp only [neg_neg,neg_zero] at e
  exact e.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left ((neg_le_neg ht.1).trans (le_max_left _ _)) hk)) (norm_nonneg _))

/-- The classical orbit and a bound on the coordinate chart are inputs.
Neither the quantum trajectory nor its error equation is an input. -/
theorem comparison {O : ι → Op E} {c : ι → ι → ι → ℝ} {J L : ℝ} {T : Slab}
    (ho : ∀ i, IsSelfAdjoint (O i)) (law : LieLaw O J c)
    (f : Test ι) (hf : ∀ y, conj (f y) = f y) (v : E)
    (hl : 0 ≤ L) (op : ∀ i, ‖O i‖ ≤ L) (x : ℝ → ι → ℝ)
    (hx : ∀ s, s ∈ T.closed → ∀ i, |x s i| ≤ L)
    (ode : ∀ s, s ∈ T.closed → ∀ i, HasDerivAt (fun u => x u i) (field f c (x s) i) s)
    (t : ℝ) (ht : t ∈ T.closed) :
    ‖err O (x t) (flow (generator O f J) t v)‖ ≤
      ‖err O (x 0) v‖ * Real.exp (driftCost f c L * T.radius) := by
  let D := generator O f J
  have hd := generatorSkew ho f hf J
  have h := both (F := deviation O D v x)
    (G := fun s => velocity O D v (field f c (x s)) s)
    (driftNonneg f c hl) (fun s hs => derivative O D v (ode s hs))
  have e := h (fun s hs => by
    rw [deviationNorm O D hd]
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg (driftNonneg f c hl) (norm_nonneg _))).mpr
    intro a
    rw [velocity, transport D hd]
    exact drift ho law f hf _ _ hl op (hx s hs) a) t ht
  rw [deviationNorm O D hd, deviationNorm O D hd, show flow D 0 v = v by simp [flow]] at e
  exact e

end Gravity.SpinDynamics
