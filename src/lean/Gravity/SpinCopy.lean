module
public import Gravity.SpinRows
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Copy limit at fixed resolution. The one-row Hamiltonian and the
many-row Fourier integral depend on the same real symbol. -/
noncomputable section
@[expose] public section
namespace Gravity.SpinCopy
open SpinWave SpinFourier SpinRows Complex Filter
open scoped ComplexInnerProductSpace ComplexConjugate

variable {ι σ : Type} [Fintype σ] [Fintype ι]

def coordinates (o : ι → Op (Row σ)) (q : Row σ) (a : ι) := expect (o a) q

def gradient (f : Test ι) (x : ι → ℝ) (p : ι) :=
  (fderiv ℝ f (point x) (EuclideanSpace.basisFun ι ℝ p)).re

def rowH (o : ι → Op (Row σ)) (n : ℕ) (f : Test ι) (q : Row σ) : Op (Row σ) :=
  ∑ p, ((n : ℝ)⁻¹ * gradient f (coordinates o q) p) • o p

def RowEquation (o : ι → Op (Row σ)) (n : ℕ) (f : Test ι) (q : ℝ → Row σ) (T : Slab) :=
  ∀ t, t ∈ T.closed → HasDerivAt q (-(I • rowH o n f (q t) (q t))) t

theorem rowHermitian {o : ι → Op (Row σ)} (ho : ∀ a, IsSelfAdjoint (o a))
    (n : ℕ) (f : Test ι) (q : Row σ) : IsSelfAdjoint (rowH o n f q) := by
  unfold IsSelfAdjoint rowH
  simp only [star_sum, star_smul, star_trivial, show ∀ a, star (o a) = o a from ho]

theorem expandField (n : ℕ) (c : ι → ι → ι → ℝ) (f : Test ι) (x : ι → ℝ) (a : ι) :
    field f (scaled n c) x a =
      ∑ p, ((n : ℝ)⁻¹ * gradient f x p) * ∑ b, c p a b * x b := by
  let e := EuclideanSpace.basisFun ι ℝ
  let d := direction (scaled n c) x a
  let D := reCLM.comp (fderiv ℝ f (point x))
  change D d = _
  rw [← e.sum_repr d, map_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [map_smul, smul_eq_mul]
  have eq : e.repr d p = (n : ℝ)⁻¹ * ∑ b, c p a b * x b := by
    rw [EuclideanSpace.basisFun_repr]
    simp [d, direction, point, scaled, Finset.mul_sum, mul_assoc]
  rw [eq, mul_right_comm]
  rfl

omit [Fintype ι] in
theorem ehrenfest {H : Op (Row σ)} (h : IsSelfAdjoint H) (A : Op (Row σ))
    {q : ℝ → Row σ} {t : ℝ} (hq : HasDerivAt q (-(I • H (q t))) t) :
    HasDerivAt (fun s => expect A (q s))
      (expect ((I • H)*A - A*(I • H)) (q t)) t := by
  have ha : HasDerivAt (fun s => A (q s)) (A (-(I • H (q t)))) t :=
    (A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hq
  have e := HasDerivAt.inner ℂ hq ha
  have eq : ⟪q t, A (-(I • H (q t)))⟫ + ⟪-(I • H (q t)), A (q t)⟫ =
      ⟪q t, ((I • H)*A - A*(I • H)) (q t)⟫ := by
    change _ = ⟪q t, I • H (A (q t)) - A (I • H (q t))⟫
    have hs : ⟪H (q t), A (q t)⟫ = ⟪q t, H (A (q t))⟫ := h.isSymmetric _ _
    rw [map_neg, inner_neg_right, inner_neg_left, inner_smul_left, hs, conj_I,
      inner_sub_right, inner_smul_right]
    ring
  rw [eq] at e
  exact reCLM.hasFDerivAt.comp_hasDerivAt t e

theorem linearExpect (o : ι → Op (Row σ)) (r : ι → ℝ) (q : Row σ) :
    expect (∑ p, r p • o p) q = ∑ p, r p * expect (o p) q := by
  let B := (reCLM.comp ((innerSL ℂ q).restrictScalars ℝ)).comp
    ((ContinuousLinearMap.apply ℂ (Row σ) q).restrictScalars ℝ)
  change B (∑ p, r p • o p) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun p _ => map_smul B (r p) (o p)

theorem lieField {o : ι → Op (Row σ)} {c : ι → ι → ι → ℝ} (law : LieLaw o 1 c)
    (n : ℕ) (f : Test ι) (q : Row σ) (a : ι) :
    expect ((I • rowH o n f q)*o a - o a*(I • rowH o n f q)) q =
      field f (scaled n c) (coordinates o q) a := by
  let r := fun p => (n : ℝ)⁻¹ * gradient f (coordinates o q) p
  have h (p : ι) : (I • r p • o p)*o a - o a*(I • r p • o p) =
      r p • ∑ b, c p a b • o b := by
    have hp := law p a
    rw [one_smul] at hp
    rw [smul_comm I, smul_mul_assoc, mul_smul_comm, ← smul_sub, hp]
  change expect ((I • ∑ p, r p • o p)*o a - o a*(I • ∑ p, r p • o p)) q = _
  rw [Finset.smul_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp only [h, linearExpect, expandField, coordinates, r]

theorem coordinatesODE {o : ι → Op (Row σ)} {c : ι → ι → ι → ℝ}
    (ho : ∀ a, IsSelfAdjoint (o a)) (law : LieLaw o 1 c)
    {n : ℕ} {f : Test ι} {q : ℝ → Row σ} {T : Slab} (ode : RowEquation o n f q T)
    (t : ℝ) (ht : t ∈ T.closed) (a : ι) :
    HasDerivAt (fun s => coordinates o (q s) a)
      (field f (scaled n c) (coordinates o (q t)) a) t := by
  rw [← lieField law]
  exact ehrenfest (rowHermitian ho n f _) (o a) (ode t ht)

theorem normRow {o : ι → Op (Row σ)} (ho : ∀ a, IsSelfAdjoint (o a))
    {n : ℕ} {f : Test ι} {q : ℝ → Row σ} {T : Slab} (ode : RowEquation o n f q T)
    (hq : ‖q 0‖ = 1) (t : ℝ) (ht : t ∈ T.closed) : ‖q t‖ = 1 := by
  have hd (s : ℝ) (hs : s ∈ T.closed) :
      HasDerivAt (fun u => expect 1 (q u) - 1) 0 s := by
    have h := (ehrenfest (rowHermitian ho n f _) 1 (ode s hs)).sub_const 1
    rw [one_mul, mul_one, sub_self] at h
    simpa [expect] using h
  have h := SpinDynamics.both (G := fun _ => 0) (K := 0) le_rfl hd
    (fun _ _ => by simp) t ht
  have e (v : Row σ) : expect 1 v = ‖v‖^2 := by
    change ⟪v, v⟫.re = _
    simp [inner_self_eq_norm_sq_to_K, sq]
  simp only [e, hq, one_pow, sub_self, norm_zero, zero_mul] at h
  have eq := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [one_pow]; exact eq)

def state (o : ι → Op (Row σ)) (n J : ℕ) (f : Test ι) (q₀ : Row σ) (t : ℝ) :=
  flow (generator (average o (n*J)) f J) t (power q₀ (n*J))

def error (o : ι → Op (Row σ)) (n J : ℕ) (f g : Test ι) (q : ℝ → Row σ) (t : ℝ) :=
  let ψ := state o n J f (q 0) t
  ‖quantize (average o (n*J)) g ψ - g (point (coordinates o (q t))) • ψ‖

/-- Neither the commutator of the empirical averages nor the initial
variance nor a drift representation occurs among the hypotheses. -/
theorem projectedEstimate [Nonempty σ] {o : ι → Op (Row σ)} {c : ι → ι → ι → ℝ}
    (ho : ∀ a, IsSelfAdjoint (o a)) (law : LieLaw o 1 c)
    {n J : ℕ} (hn : 0 < n) (hj : 0 < J) {f : Test ι} (hf : ∀ y, conj (f y) = f y)
    (g : Test ι) {q : ℝ → Row σ} {T : Slab} {L : ℝ} (unit : ∀ s, s ∈ T.closed → ‖q s‖ = 1)
    (ode : ∀ s, s ∈ T.closed → ∀ a, HasDerivAt (fun u => coordinates o (q u) a)
      (field f (scaled n c) (coordinates o (q s)) a) s)
    (hl : 0 ≤ L) (op : ∀ a, ‖o a‖ ≤ L)
    (t : ℝ) (ht : t ∈ T.closed) :
    error o n J f g q t ≤
      (readCost g * (2*L)) * Real.exp (driftCost f (scaled n c) L*T.radius) / Real.sqrt (n*J : ℕ) := by
  have hq := unit 0 T.zero
  have hnJ := Nat.mul_pos hn hj
  have ha := SpinRows.hermitian ho (n*J)
  have e := SpinDynamics.comparison ha (averageLaw law hn hj) f hf (power (q 0) (n*J)) hl
    (fun a => (uniform o hnJ a).trans (op a)) (fun s => coordinates o (q s))
    (fun s hs a => (expectBound (unit s hs) _).trans (op a))
    ode t ht
  have init := initial hnJ ho hq hl op
  refine (readout ha g (coordinates o (q t)) (state o n J f (q 0) t)).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (e.trans (mul_le_mul_of_nonneg_right init (Real.exp_pos _).le)) (readNonneg g)).trans_eq ?_
  ring

theorem estimate [Nonempty σ] {o : ι → Op (Row σ)} {c : ι → ι → ι → ℝ}
    (ho : ∀ a, IsSelfAdjoint (o a)) (law : LieLaw o 1 c)
    {n J : ℕ} (hn : 0 < n) (hj : 0 < J) {f : Test ι} (hf : ∀ y, conj (f y) = f y)
    (g : Test ι) {q : ℝ → Row σ} {T : Slab} {L : ℝ} (ode : RowEquation o n f q T)
    (hq : ‖q 0‖ = 1) (hl : 0 ≤ L) (op : ∀ a, ‖o a‖ ≤ L)
    (t : ℝ) (ht : t ∈ T.closed) :
    error o n J f g q t ≤
      (readCost g * (2*L)) * Real.exp (driftCost f (scaled n c) L*T.radius) / Real.sqrt (n*J : ℕ) := by
  exact projectedEstimate ho law hn hj hf g (normRow ho ode hq)
    (coordinatesODE ho law ode) hl op t ht

theorem projectedLimit [Nonempty σ] {o : ι → Op (Row σ)} {c : ι → ι → ι → ℝ}
    (ho : ∀ a, IsSelfAdjoint (o a)) (law : LieLaw o 1 c)
    {n : ℕ} (hn : 0 < n) {f : Test ι} (hf : ∀ y, conj (f y) = f y)
    (g : Test ι) {q : ℝ → Row σ} {T : Slab} (unit : ∀ s, s ∈ T.closed → ‖q s‖ = 1)
    (ode : ∀ s, s ∈ T.closed → ∀ a, HasDerivAt (fun u => coordinates o (q u) a)
      (field f (scaled n c) (coordinates o (q s)) a) s)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J : ℕ in atTop, ∀ t : ℝ, t ∈ T.closed → error o n J f g q t < ε := by
  let L := ∑ a, ‖o a‖
  have hl : 0 ≤ L := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have op (a : ι) : ‖o a‖ ≤ L := Finset.single_le_sum (fun i _ => norm_nonneg (o i))
    (Finset.mem_univ a)
  have r := SpinLimit.rateLimit (readCost g * (2*L)) (driftCost f (scaled n c) L) T.radius
  have step := (tendsto_atTop_mono (f := id) (g := fun J : ℕ => n*J)
    (fun j => Nat.le_mul_of_pos_left j hn) tendsto_id)
  filter_upwards [eventually_gt_atTop 0, (r.comp step).eventually (gt_mem_nhds hε)] with J hj hJ
  exact fun t ht => (projectedEstimate ho law hn hj hf g unit ode hl op t ht).trans_lt hJ

theorem uniformLimit [Nonempty σ] {o : ι → Op (Row σ)} {c : ι → ι → ι → ℝ}
    (ho : ∀ a, IsSelfAdjoint (o a)) (law : LieLaw o 1 c)
    {n : ℕ} (hn : 0 < n) {f : Test ι} (hf : ∀ y, conj (f y) = f y)
    (g : Test ι) {q : ℝ → Row σ} {T : Slab} (ode : RowEquation o n f q T)
    (hq : ‖q 0‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J : ℕ in atTop, ∀ t : ℝ, t ∈ T.closed → error o n J f g q t < ε := by
  exact projectedLimit ho law hn hf g (normRow ho ode hq) (coordinatesODE ho law ode) hε

end Gravity.SpinCopy
