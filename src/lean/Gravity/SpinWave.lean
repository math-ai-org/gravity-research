module
public import Gravity.SpinLimit
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! One frequency of the quantization in §3.3. Work in operator norm
when differentiating, and estimate the result on the specified vector. -/
noncomputable section
@[expose] public section
namespace Gravity.SpinWave
open NormedSpace Complex Set SpinLimit

abbrev Op (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] := E →L[ℂ] E

variable {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [Fintype ι]

def flow (D : Op E) (s : ℝ) : Op E := NormedSpace.exp (s • D)

theorem isometry {D : Op E} (h : star D = -D) (s : ℝ) (v : E) :
    ‖flow D s v‖ = ‖v‖ := by
  let +nondep : NormedAlgebra ℚ (Op E) := .restrictScalars ℚ ℝ (Op E)
  apply ContinuousLinearMap.norm_map_of_mem_unitary
  apply exp_mem_unitary_of_mem_skewAdjoint
  change star (s • D) = -(s • D)
  rw [star_smul, star_trivial, h, smul_neg]

omit [CompleteSpace E] in
theorem evalDeriv {f : ℝ → Op E} {d : Op E} {s : ℝ} (hf : HasDerivAt f d s) (v : E) :
    HasDerivAt (fun t => f t v) (d v) s :=
  ((ContinuousLinearMap.apply ℂ E v).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s hf

omit [CompleteSpace E] in
theorem evalSum (A : ι → Op E) (v : E) : (∑ i, A i) v = ∑ i, A i v :=
  map_sum (ContinuousLinearMap.apply ℂ E v) A _

theorem right (D : Op E) (s : ℝ) : HasDerivAt (flow D) (flow D s * D) s :=
  hasDerivAt_exp_smul_const D s

theorem left (D : Op E) (s : ℝ) : HasDerivAt (flow D) (D * flow D s) s :=
  hasDerivAt_exp_smul_const' D s

/-- The Heisenberg derivative includes both endpoints of the product. -/
theorem conjugate (D B : Op E) (c s : ℝ) (v : E) :
    HasDerivAt (fun u => flow D (c-u) (B (flow D u v)))
      (flow D (c-s) ((B*D - D*B) (flow D s v))) s := by
  have first : HasDerivAt (fun u => flow D (c-u)) (-(flow D (c-s)*D)) s := by
    simpa [Function.comp_def] using (right D (c-s)).scomp s ((hasDerivAt_id' s).const_sub c)
  have h := (first.mul_const B).mul (left D s)
  rw [neg_mul, neg_mul, neg_add_eq_sub, mul_assoc, mul_assoc, mul_assoc,
    ← mul_sub, ← mul_assoc B, ← mul_assoc D, ← sub_mul] at h
  exact evalDeriv h v

def wave (O : ι → Op E) (ξ : ι → ℝ) : Op E := ∑ i, ξ i • (I • O i)
def angle (x ξ : ι → ℝ) : ℂ := ↑(∑ i, ξ i * x i) * I
def scalar (x ξ : ι → ℝ) := Complex.exp (angle x ξ)
def center (O : ι → Op E) (x ξ : ι → ℝ) : Op E :=
  wave O ξ - angle x ξ • 1
def err (O : ι → Op E) (x : ι → ℝ) (v : E) (a : ι) := O a v - x a • v

theorem skew {O : ι → Op E} (ho : ∀ i, IsSelfAdjoint (O i)) (ξ : ι → ℝ) :
    star (wave O ξ) = -wave O ξ := by
  simp only [wave, star_sum, star_smul, star_trivial, Complex.star_def, conj_I,
    show ∀ i, star (O i) = O i from ho, neg_smul, smul_neg, Finset.sum_neg_distrib]

theorem skewCenter {O : ι → Op E} (ho : ∀ i, IsSelfAdjoint (O i)) (x ξ : ι → ℝ) :
    star (center O x ξ) = -center O x ξ := by
  rw [center, star_sub, skew ho, star_smul, star_one]
  simp [angle]
  abel

theorem split (O : ι → Op E) (x ξ : ι → ℝ) :
    NormedSpace.exp (wave O ξ) = scalar x ξ • flow (center O x ξ) 1 := by
  let +nondep : NormedAlgebra ℚ (Op E) := .restrictScalars ℚ ℝ (Op E)
  let z := angle x ξ
  have h : algebraMap ℂ (Op E) z + center O x ξ = wave O ξ := by
    rw [Algebra.algebraMap_eq_smul_one, center, add_sub_cancel]
  rw [← h, exp_add_of_commute (Algebra.commutes _ _), ← algebraMap_exp_comm,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, flow, one_smul,
      scalar, Complex.exp_eq_exp_ℂ]

omit [CompleteSpace E] in
theorem centered (O : ι → Op E) (x ξ : ι → ℝ) (v : E) :
    center O x ξ v = ∑ i, ξ i • (I • err O x v i) := by
  change (∑ i, ξ i • (I • O i)) v - angle x ξ • v = _
  simp only [evalSum, err, smul_sub, Finset.sum_sub_distrib]
  apply congrArg ((∑ i, (ξ i • (I • O i)) v) - ·)
  rw [angle, mul_smul, Complex.coe_smul, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul, smul_comm I]

omit [CompleteSpace E] in
theorem errorNorm (O : ι → Op E) (x : ι → ℝ) (v : E) :
    ‖fun i => I • err O x v i‖ = ‖err O x v‖ := by
  change ‖I • err O x v‖ = _
  rw [norm_smul, norm_I, one_mul]

attribute [local instance] InnerProductSpace.rclikeToReal

def orbit {O : ι → Op E} (ho : ∀ i, IsSelfAdjoint (O i))
    (x ξ : ι → ℝ) (v : E) :
    Orbit v (fun i => I • err O x v i) ξ where
  U s := ((flow (center O x ξ) s).restrictScalars ℝ).toLinearMap
  start := by change flow _ 0 v = v; simp [flow]
  iso s := isometry (skewCenter ho x ξ) s
  ode s := by
    rw [← centered]
    exact evalDeriv (right (center O x ξ) s) v

theorem waveError {O : ι → Op E} (ho : ∀ i, IsSelfAdjoint (O i))
    (x ξ : ι → ℝ) (v : E) :
    ‖NormedSpace.exp (wave O ξ) v - scalar x ξ • v‖ ≤ weight ξ * ‖err O x v‖ := by
  rw [split O x]
  change ‖scalar x ξ • flow (center O x ξ) 1 v - scalar x ξ • v‖ ≤ _
  rw [← smul_sub, norm_smul, scalar, angle, norm_exp_ofReal_mul_I, one_mul]
  have h := phase (orbit ho x ξ v) (show (0:ℝ) ≤ 1 by norm_num)
  rw [errorNorm, mul_one] at h
  exact h

/-- The row structure constants here include the factor h. -/
def LieLaw (O : ι → Op E) (J : ℝ) (c : ι → ι → ι → ℝ) :=
  ∀ p a, J • ((I • O p)*O a - O a*(I • O p)) = ∑ b, c p a b • O b

def coeff (c : ι → ι → ι → ℝ) (ξ : ι → ℝ) (a b : ι) :=
  ∑ p, ξ p * c p a b

def symbol (c : ι → ι → ι → ℝ) (ξ x : ι → ℝ) (a : ι) :=
  ∑ b, coeff c ξ a b * x b

omit [CompleteSpace E] in
theorem bracket {O : ι → Op E} {c : ι → ι → ι → ℝ} {J : ℝ}
    (law : LieLaw O J c) (x ξ : ι → ℝ) (a : ι) :
    J • (center O x ξ * O a - O a * center O x ξ) =
      ∑ b, coeff c ξ a b • O b := by
  rw [center, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    sub_sub_sub_cancel_right, wave, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
    Finset.smul_sum]
  have h (i : ι) : J • ((ξ i • I • O i)*O a - O a*(ξ i • I • O i)) =
      ∑ b, ξ i • c i a b • O b := by
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, smul_comm J, law, Finset.smul_sum]
  simp only [h]
  rw [Finset.sum_comm]
  simp only [coeff, Finset.sum_smul, mul_smul]

theorem orderedBound {O : ι → Op E} (ho : ∀ i, IsSelfAdjoint (O i))
    (x ξ : ι → ℝ) (v : E) (L s : ℝ) (hs : s ∈ Icc 0 1)
    (op : ∀ b, ‖O b‖ ≤ L) (hx : ∀ b, |x b| ≤ L) (b : ι) :
    ‖flow (center O x ξ) (1-s) (O b (flow (center O x ξ) s v)) - x b • v‖ ≤
      (1+L*weight ξ)*‖err O x v‖ := by
  have h := insertion (orbit ho x ξ v) ((O b).restrictScalars ℝ) (x b) L s hs
    (by rw [ContinuousLinearMap.norm_restrictScalars]; exact op b) (hx b)
    (by rw [errorNorm]; exact norm_le_pi_norm (err O x v) b)
  rw [errorNorm] at h
  exact h

def cost (c : ι → ι → ι → ℝ) (ξ : ι → ℝ) (L : ℝ) (a : ι) :=
  (∑ b, |coeff c ξ a b|) * (1+L*weight ξ)

theorem driftOfInsertion {O : ι → Op E} {c : ι → ι → ι → ℝ} {J : ℝ}
    (law : LieLaw O J c)
    (x ξ : ι → ℝ) (v : E) (B : ℝ)
    (ordered : ∀ u ∈ Icc (0:ℝ) 1, ∀ b,
      ‖flow (center O x ξ) (1-u) (O b (flow (center O x ξ) u v)) - x b • v‖ ≤ B)
    (a : ι) :
    ‖J • (NormedSpace.exp (wave O ξ) (O a v) - O a (NormedSpace.exp (wave O ξ) v)) -
      scalar x ξ • (symbol c ξ x a • v)‖ ≤ (∑ b, |coeff c ξ a b|) * B := by
  let D := center O x ξ
  let g (u : ℝ) := -(J • flow D (1-u) (O a (flow D u v))) - u • (symbol c ξ x a • v)
  let d (u : ℝ) := ∑ b, coeff c ξ a b •
    (flow D (1-u) (O b (flow D u v)) - x b • v)
  have hd (u : ℝ) : HasDerivAt g (d u) u := by
    have h := ((conjugate D (O a) 1 u v).const_smul J).neg.sub
      ((hasDerivAt_id' u).smul_const (symbol c ξ x a • v))
    rw [one_smul, ← smul_neg J (flow D (1-u) _), ← map_neg (flow D (1-u))] at h
    have eq (w : E) : -((O a * D - D * O a) w) = (D * O a - O a * D) w :=
      neg_sub _ _
    have realMap (A : Op E) (r : ℝ) (w : E) : A (r • w) = r • A w :=
      map_smul (A.restrictScalars ℝ) r w
    rw [eq, ← realMap (flow D (1-u)) J] at h
    have br (w : E) : J • ((D * O a - O a * D) w) = ∑ b, coeff c ξ a b • O b w := by
      change (J • (D * O a - O a * D)) w = _
      rw [bracket law, evalSum]; rfl
    rw [br, map_sum] at h
    simpa only [g, d, realMap, smul_sub, Finset.sum_sub_distrib,
      symbol, Finset.sum_smul, mul_smul] using! h
  have hb (u : ℝ) (hu : u ∈ Ico 0 1) : ‖d u‖ ≤ (∑ b, |coeff c ξ a b|) * B := by
    rw [Finset.sum_mul]
    apply (norm_sum_le _ _).trans
    refine Finset.sum_le_sum fun b _ => ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      (ordered u (Ico_subset_Icc_self hu) b) (abs_nonneg _)
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun u _ => (hd u).hasDerivWithinAt) hb 1 (by constructor <;> norm_num)
  have f0 (w : E) : flow D 0 w = w := by simp [flow]
  simp only [g, sub_self, sub_zero, f0, zero_smul, one_smul, mul_one] at h
  rw [split O x]
  change ‖J • (scalar x ξ • flow D 1 (O a v) - O a (scalar x ξ • flow D 1 v)) -
    scalar x ξ • (symbol c ξ x a • v)‖ ≤ _
  rw [map_smul, ← smul_sub, smul_comm J, ← smul_sub, norm_smul, scalar, angle,
    norm_exp_ofReal_mul_I, one_mul, smul_sub]
  refine le_trans (le_of_eq (congrArg norm ?_)) h
  abel

theorem driftMode {O : ι → Op E} {c : ι → ι → ι → ℝ} {J : ℝ}
    (ho : ∀ i, IsSelfAdjoint (O i)) (law : LieLaw O J c)
    (x ξ : ι → ℝ) (v : E) (L : ℝ) (op : ∀ b, ‖O b‖ ≤ L) (hx : ∀ b, |x b| ≤ L)
    (a : ι) :
    ‖J • (NormedSpace.exp (wave O ξ) (O a v) - O a (NormedSpace.exp (wave O ξ) v)) -
      scalar x ξ • (symbol c ξ x a • v)‖ ≤ cost c ξ L a * ‖err O x v‖ := by
  rw [cost, mul_assoc]
  exact driftOfInsertion law x ξ v _ (fun u hu => orderedBound ho x ξ v L u hu op hx) a

end Gravity.SpinWave
