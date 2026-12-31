module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-! The covariance estimate on a finite set. The input is a positive semidefinite
real quadratic form. The identification with pure-state Fisher information and
the continuum hypotheses are separate from this finite inequality. -/
noncomputable section
@[expose] public section
namespace Gravity.CellFluctuations

def companion (x : ℝ) := Real.sqrt (2 - x^2)

theorem companion_sq (x : ℝ) (hx : |x| ≤ 1) : (companion x)^2 = 2 - x^2 := by
  have h := abs_le.mp hx
  exact Real.sq_sqrt (by nlinarith [h.1,h.2])

theorem companion_one (x : ℝ) (hx : |x| ≤ 1) : 1 ≤ companion x := by
  have h := abs_le.mp hx
  have hn : 0 ≤ companion x := Real.sqrt_nonneg _
  nlinarith [companion_sq x hx, h.1, h.2]

theorem companion_lip (x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |companion x - companion y| ≤ |x - y| := by
  have h : (companion x - companion y) * (companion x + companion y) =
      (y - x)*(y + x) := by
    nlinarith [companion_sq x hx, companion_sq y hy]
  have ha := congrArg (fun z : ℝ => |z|) h
  change |(companion x - companion y) * (companion x + companion y)| =
      |(y - x)*(y + x)| at ha
  have hb : 2 ≤ companion x + companion y := by
    linarith [companion_one x hx, companion_one y hy]
  rw [abs_mul, abs_mul, abs_of_pos (show 0 < companion x + companion y by linarith),
      abs_sub_comm y x] at ha
  have hc : |y + x| ≤ 2 := by linarith [abs_add_le y x]
  nlinarith [mul_le_mul_of_nonneg_left hb (abs_nonneg (companion x - companion y)),
    mul_le_mul_of_nonneg_left hc (abs_nonneg (x-y))]

theorem pair_bound (c x y d : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hd : |x-y| ≤ d) :
    c*x*y + c*companion x*companion y ≤ 2*c + max (-c) 0 * d^2 := by
  let r := ((x-y)^2 + (companion x - companion y)^2)/2
  have hr : 0 ≤ r := by unfold r; positivity
  have hg := (companion_lip x y hx hy).trans hd
  have h1 : (x-y)^2 ≤ d^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hd 2
  have h2 : (companion x - companion y)^2 ≤ d^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hg 2
  have hu : r ≤ d^2 := by unfold r; linarith
  have he : x*y + companion x*companion y = 2 - r := by
    unfold r
    nlinarith [companion_sq x hx, companion_sq y hy]
  have hm := mul_le_mul (le_max_left (-c) (0:ℝ)) hu hr (le_max_right _ _)
  calc
    _ = c*(2-r) := by rw [← he]; ring
    _ ≤ _ := by linarith

variable {ι : Type*} [Fintype ι]
def V (C : ι → ι → ℝ) (f : ι → ℝ) : ℝ := ∑ i, ∑ j, C i j * f i * f j
def budget (C d : ι → ι → ℝ) : ℝ := ∑ i, ∑ j, max (-C i j) 0 * (d i j)^2

theorem local_bound (C d : ι → ι → ℝ) (f : ι → ℝ)
    (psd : ∀ u, 0 ≤ V C u) (unit : ∀ i, |f i| ≤ 1)
    (diff : ∀ i j, |f i - f j| ≤ d i j) :
    4 * V C f ≤ 2 * (4 * V C (fun _ => 1)) + 4 * budget C d := by
  have h : V C f + V C (fun i => companion (f i)) ≤
      2 * V C (fun _ => 1) + budget C d := by
    unfold V budget
    simp only [mul_one, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      pair_bound (C i j) (f i) (f j) (d i j) (unit i) (unit j) (diff i j)
  linarith [psd (fun i => companion (f i))]

omit [Fintype ι] in
/-- On the inner band the trace component alone contributes
2 B² s² |ξ|⁴ / 3. The hypotheses give the shell count relative to
the number of cells, the form factor, and the frequency floor. -/
theorem trace_shell (shell : Finset ι) (B N M fraction s₀ c : ℝ)
    (s freq : ι → ℝ) (hN : 0 < N) (hs₀ : 0 ≤ s₀) (hc : 0 ≤ c*M)
    (count : fraction*N ≤ (shell.card : ℝ))
    (form : ∀ k ∈ shell, s₀ ≤ s k) (band : ∀ k ∈ shell, c*M ≤ freq k) :
    (fraction * (2*B^2/3) * s₀^2 * c^4) * M^4 ≤
      (∑ k ∈ shell, (2*B^2/3) * (s k)^2 * (freq k)^4) / N := by
  apply (le_div_iff₀ hN).mpr
  calc
    _ = (fraction*N) * (2*B^2/3 * s₀^2 * (c*M)^4) := by ring
    _ ≤ (shell.card : ℝ) * (2*B^2/3 * s₀^2 * (c*M)^4) :=
      mul_le_mul_of_nonneg_right count (by positivity)
    _ = ∑ _k ∈ shell, 2*B^2/3 * s₀^2 * (c*M)^4 := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun k hk => ?_
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs₀ (form k hk) 2) (by positivity))
        (pow_le_pow_left₀ hc (band k hk) 4) (by positivity) (by positivity)

/-- If the constant test carries at most K/M information, the
uncertainty bound forces the other test to carry at least 4 b² M/K. -/
theorem mode_lower (i j b K M : ℝ) (hj : 0 ≤ j) (hK : 0 < K)
    (hM : 0 < M) (small : i ≤ K/M) (uncertainty : 4*b^2 ≤ i*j) :
    4*b^2*M/K ≤ j := by
  rw [div_le_iff₀ hK]
  calc
    _ ≤ i*j*M := mul_le_mul_of_nonneg_right uncertainty hM.le
    _ = j*(i*M) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((le_div_iff₀ hM).mp small) hj

end Gravity.CellFluctuations
