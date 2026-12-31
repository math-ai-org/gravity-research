module
public import Gravity.SpinContinuum
public import Gravity.ScalarProbe

/-! Measurements after evolution. A second Hamiltonian acts on the
output of the first spin evolution. The intermediate state need not
factorize. -/
noncomputable section
@[expose] public section
namespace Gravity.SpinPulse
open SpinWave SpinFourier SpinRows SpinCopy SpinChart SpinRealization SpinContinuum Filter
open scoped ComplexInnerProductSpace Topology

variable {σ V : Type} [Fintype σ] [Nonempty σ] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {n : ℕ} {C : Chart V σ n} {K : Set V} {H : V → ℝ}

abbrev Train (σ : Type) (n : ℕ) := ∀ J : ℕ, Many σ (n*J)

def Ready (D : Device C K H) (x : V) (ψ : Train σ n) :=
  (∀ J, ‖ψ J‖ = 1) ∧
  Tendsto (fun J => ‖err (average D.o (n*J)) (coordinates D.o (row C x)) (ψ J)‖)
    atTop (𝓝 0)

theorem start (D : Device C K H) (hn : 0 < n) {x : V} (h : ‖encode C x‖ < 1) :
    Ready D x (fun J => power (row C x) (n*J)) := by
  have u := chartUnit C h
  refine ⟨fun _ => normalized u _, ?_⟩
  let L := ∑ a, ‖D.o a‖
  have hl : 0 ≤ L := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have op (a : Fin D.m) : ‖D.o a‖ ≤ L :=
    Finset.single_le_sum (fun i _ => norm_nonneg (D.o i)) (Finset.mem_univ a)
  have rate := SpinLimit.rateLimit (2*L) 0 0
  simp only [zero_mul, Real.exp_zero, mul_one] at rate
  have step := tendsto_atTop_mono (f := id) (g := fun J : ℕ => n*J)
    (fun j => Nat.le_mul_of_pos_left j hn) tendsto_id
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (rate.comp step)
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [eventually_gt_atTop 0] with J hj
  exact SpinRows.initial (Nat.mul_pos hn hj) D.ho u hl op

def evolve (D : Device C K H) (f : Test (Fin D.m)) (t : ℝ) (ψ : Train σ n) : Train σ n :=
  fun J => flow (generator (average D.o (n*J)) f J) t (ψ J)

theorem step (D : Device C K H) (hn : 0 < n)
    (regular : ∀ x ∈ K, ‖encode C x‖ < 1)
    {G : V → ℝ} (smooth : SmoothNear K G) (f : Test (Fin D.m))
    (realF : ∀ y, star (f y) = f y) (rep : ∀ x ∈ K, Represents C D.o f G x)
    {Z : ℝ → V} {T : Slab} (path : Trajectory C K G Z T)
    {ψ : Train σ n} (input : Ready D (Z 0) ψ) {t : ℝ} (ht : t ∈ T.closed) :
    Ready D (Z t) (evolve D f t ψ) := by
  refine ⟨fun J => (isometry
    (generatorSkew (SpinRows.hermitian D.ho _) f realF _) _ _).trans (input.1 J), ?_⟩
  let L := ∑ a, ‖D.o a‖
  have hl : 0 ≤ L := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have op (a : Fin D.m) : ‖D.o a‖ ≤ L :=
    Finset.single_le_sum (fun i _ => norm_nonneg (D.o i)) (Finset.mem_univ a)
  obtain ⟨c, law⟩ := SpinExistence.constants D.ho D.span
  let x := fun s => coordinates D.o (row C (Z s))
  have ode (s : ℝ) (hs : s ∈ T.closed) (a : Fin D.m) :
      HasDerivAt (fun u => x u a) (field f (scaled n c) (x s) a) s := by
    obtain ⟨mem, v, dz, ham⟩ := path s hs
    exact canonical C D.ho law dz (regular _ mem)
      ((smooth _ mem).self_of_nhds.differentiableAt (by simp)) ham (rep _ mem) a
  have limit := input.2.mul_const (Real.exp (driftCost f (scaled n c) L * T.radius))
  rw [zero_mul] at limit
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds limit
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [eventually_gt_atTop 0] with J hj
  exact SpinDynamics.comparison (SpinRows.hermitian D.ho _) (averageLaw law hn hj)
    f realF (ψ J) hl (fun a => (uniform D.o (Nat.mul_pos hn hj) a).trans (op a)) x
    (fun s hs a => (expectBound (chartUnit C (regular _ (path s hs).1)) _).trans (op a))
    ode t ht

def reading (D : Device C K H) (ψ : Train σ n) (J : ℕ) :=
  expect (quantize (average D.o (n*J)) D.f) (ψ J)

theorem read (D : Device C K H) {x : V} (hx : x ∈ K) {ψ : Train σ n}
    (input : Ready D x ψ) : Tendsto (reading D ψ) atTop (𝓝 (H x)) := by
  have limit := input.2.const_mul (readCost D.f)
  rw [mul_zero] at limit
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [limit.eventually (gt_mem_nhds hε)] with J hj
  let A := quantize (average D.o (n*J)) D.f
  have eq : reading D ψ J - H x =
      ⟪ψ J, A (ψ J) - (H x : ℂ) • ψ J⟫.re := by
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, input.1 J]
    simp [reading, expect, A]
  rw [Real.dist_eq, eq]
  refine (Complex.abs_re_le_norm _).trans_lt ((norm_inner_le_norm _ _).trans_lt ?_)
  rw [input.1 J, one_mul, ← value C D.hf (D.rep x hx)]
  exact (readout (SpinRows.hermitian D.ho _) D.f _ _).trans_lt hj


def sample (D : Device C K H) (L : V →L[ℝ] ℝ) (x : V) (t s : ℝ) :=
  reading D (evolve D (D.test L) s (fun J => state D.o n J D.f (row C x) t))

theorem displaced (D : Device C K H) (hn : 0 < n)
    (regular : ∀ x ∈ K, ‖encode C x‖ < 1) (smooth : SmoothNear K H)
    {Z : ℝ → V} {T : Slab} {t : ℝ} (path : Trajectory C K H Z T) (ht : t ∈ T.closed)
    {L : V →L[ℝ] ℝ} {d : V} (dual : ∀ y, C.form d y = L y)
    {s : ℝ} (stay : ∀ r : ℝ, |r| ≤ |s| → Z t + r • d ∈ K) :
    Tendsto (sample D L (Z 0) t s) atTop (𝓝 (H (Z t + s • d))) := by
  have h₀ : 0 ∈ T.closed := T.zero
  have ready := start D hn (regular _ (path 0 h₀).1)
  have first := step D hn regular smooth D.f D.hf D.rep path ready ht
  let Y := fun r : ℝ => Z t + r • d
  have pulse : Trajectory C K L Y (Slab.segment s) := by
    intro r hr
    refine ⟨stay r (by simpa only [Slab.segmentRadius] using Slab.bound hr), d, ?_, fun y => ?_⟩
    · simpa only [one_smul] using! ((hasDerivAt_id' r).smul_const d).const_add (Z t)
    rw [dual, L.hasFDerivAt.fderiv]
  have hY : Y 0 = Z t := by simp [Y]
  rw [← hY] at first
  have second := step D hn regular (G := L)
    (fun _ _ => Eventually.of_forall fun _ => L.contDiff.contDiffAt)
    (D.test L) (D.realTest L) (D.out L) pulse first (Slab.finish s)
  exact read D (stay _ le_rfl) second

/-- Use three separate pulse preparations with a fixed nonzero pulse
size. The denominator does not depend on J. -/
theorem central (D : Device C K H) (hn : 0 < n)
    (regular : ∀ x ∈ K, ‖encode C x‖ < 1) (smooth : SmoothNear K H)
    {Z : ℝ → V} {T : Slab} {t : ℝ} (path : Trajectory C K H Z T) (ht : t ∈ T.closed)
    {L : V →L[ℝ] ℝ} {d : V} (dual : ∀ y, C.form d y = L y)
    {s : ℝ} (hs : s ≠ 0) (stay : ∀ r : ℝ, |r| ≤ |s| → Z t + r • d ∈ K)
    (A b D₀ p c l : ℝ)
    (scalar : ∀ r, |r| ≤ |s| → H (Z t + r • d) = ScalarProbe.energy A b D₀ p c l r) :
    Tendsto (fun J => (sample D L (Z 0) t s J + sample D L (Z 0) t (-s) J -
      2 * sample D L (Z 0) t 0 J) / s^2) atTop (𝓝 (A*p^2 + 2*b*p + D₀)) := by
  have pulse (r : ℝ) (hr : |r| ≤ |s|) :
      Tendsto (sample D L (Z 0) t r) atTop (𝓝 (ScalarProbe.energy A b D₀ p c l r)) := by
    rw [← scalar _ hr]
    exact displaced D hn regular smooth path ht dual fun w hw => stay w (hw.trans hr)
  have h := (((pulse s le_rfl).add (pulse (-s) (abs_neg s).le)).sub
    ((pulse 0 (by simp)).const_mul 2)).div_const (s^2)
  rw [← ScalarProbe.central A b D₀ p c l s hs]
  exact h

end Gravity.SpinPulse
