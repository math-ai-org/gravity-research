module
public import Gravity.Base
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

/-! Appendix I. Consequences of the weak-gate estimates, the spectral
witness for orbit closure, and the two-scalar curvature test. -/
noncomputable section
@[expose] public section
namespace Gravity.Probes
open Filter Topology

/-- The two pure remainders suffice, even for mixed words. -/
theorem mixedBound (a b : ℝ) :
    a^4 + a^2*b + b^2 ≤ 3/2*(a^4+b^2) := by
  nlinarith [sq_nonneg (a^2-b)]

/-- The defect of joining two returns vanishes with the three errors.
The leading coefficients need not converge individually. -/
theorem mergeLimit {ι : Type} {l : Filter ι} [l.NeBot]
    (A B C x y q : ι → ℝ) (a b c : ℝ)
    (ha : Tendsto A l (𝓝 a)) (hb : Tendsto B l (𝓝 b)) (hc : Tendsto C l (𝓝 c))
    (ea : Tendsto (fun i => A i - (x i + y i + q i)) l (𝓝 0))
    (eb : Tendsto (fun i => B i - (x i + q i)) l (𝓝 0))
    (ec : Tendsto (fun i => C i - y i) l (𝓝 0)) : a = b + c := by
  have eq : (fun i => A i - (B i + C i)) =
      (fun i => (A i - (x i+y i+q i)) - ((B i - (x i+q i)) + (C i-y i))) := by
    funext i
    ring
  have hz : Tendsto (fun i => A i - (B i + C i)) l (𝓝 0) := by
    rw [eq]
    simpa using ea.sub (eb.add ec)
  exact sub_eq_zero.mp (tendsto_nhds_unique (ha.sub (hb.add hc)) hz)

/-- Isotropy leaves two coefficients. A single compensated comparison
at the temporal unit suffices to select the indefinite combination. -/
theorem boost (a b : ℝ)
    (test : a*(5/3)^2 + b*(4/3)^2 = a) : a + b = 0 := by
  linarith

theorem nullIncrement (a b t x k v w h : ℝ)
    (test : a*(5/3)^2 + b*(4/3)^2 = a) (null : k^2 = v) :
    (a*(t+h*k)^2 + b*(x+2*h*w+h^2*v)) + (a*(t-h*k)^2 + b*(x-2*h*w+h^2*v))
      - 2*(a*t^2 + b*x) = 0 := by
  have hb : b = -a := by linarith only [boost a b test]
  rw [hb]
  linear_combination 2*a*h^2 * null

/-- On two probes the projection cannot register two equal pure
outcomes on the antisymmetric input. -/
theorem darkCoincidence (r s t u : ℂ) (rank : r*u = s*t) :
    r*s - s*r = 0 ∧ r*u - s*t = 0 ∧ t*s - u*r = 0 ∧ t*u - u*t = 0 := by
  rw [rank, mul_comm t s, mul_comm u r, rank]
  simp [mul_comm]

/-- The time-space Ricci minor is the squared area of the two
target derivatives in the orthogonal ray coordinates. -/
theorem ricciMinor (x y u v a : ℝ) :
    (x^2+a^2*u^2)*(y^2+a^2*v^2) - (x*y+a^2*u*v)^2 =
      a^2*(x*v-y*u)^2 := by ring

/-- The launched normal acceleration creates an independent direction. -/
theorem rankGrowth (k f tangent : ℝ) (hk : k ≠ 0) (hf : f ≠ 0) :
    ((-k*f^2)^2+1^2*tangent^2)*(0^2+1^2*f^2) -
      ((-k*f^2)*0+1^2*tangent*f)^2 > 0 := by
  rw [ricciMinor]
  simp
  positivity

/-- On a centred, unit-variance generator the squared normal
acceleration is its fourth moment minus one. -/
theorem variance {ι : Type} [Fintype ι] (p e : ι → ℝ)
    (norm : ∑ i, p i = 1) (unit : ∑ i, p i * e i^2 = 1) :
    ∑ i, p i * (e i^2-1)^2 = (∑ i, p i * e i^4) - 1 := by
  have eq (i : ι) : p i*(e i^2-1)^2 =
      p i*e i^4 - 2*(p i*e i^2) + p i := by ring
  simp_rw [eq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, unit, norm]
  ring

/-- Exact fourth-moment equality rules out any further supported
frequency. No upper bound on the number of energy levels is needed. -/
theorem twoFrequencies {ι : Type} [Fintype ι] (p e : ι → ℝ)
    (nonneg : ∀ i, 0 ≤ p i)
    (norm : ∑ i, p i = 1) (unit : ∑ i, p i * e i^2 = 1) :
    (∑ i, p i * e i^4) = 1 ↔ ∀ i, 0 < p i → e i^2 = 1 := by
  rw [← sub_eq_zero, ← variance p e norm unit,
      Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (nonneg i) (sq_nonneg _))]
  constructor
  · intro h i hi
    have hzero := (mul_eq_zero.mp (h i (Finset.mem_univ i))).resolve_left hi.ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hzero)
  · intro h i _
    rcases (nonneg i).eq_or_lt with hp | hp
    · rw [← hp, zero_mul]
    · simp [h i hp]

/-- Squared overlap of two latitude states. Here a and b are the
populations, and 2x is their relative phase change. -/
theorem latitudeOverlap (a b x : ℝ) (norm : a+b = 1) :
    (a+b*Real.cos (2*x))^2 + (b*Real.sin (2*x))^2 = 1-4*a*b*Real.sin x^2 := by
  have h := Real.sin_sq_add_cos_sq (2*x)
  have k := Real.sin_sq_add_cos_sq x
  rw [Real.cos_two_mul] at h ⊢
  linear_combination b^2*h + 4*a*b*k + (a+b+1)*norm

/-- For s = sin θ in (0,1) compare the same coordinate separation s*x
on a latitude and on the equator. The two initial fidelities differ. -/
theorem latitudeSeparation (s x : ℝ) (hs : 0 < s) (small : s < 1)
    (pos : 0 < x) (range : x < Real.pi) :
    1 - Real.sin (s*x)^2 < 1 - s^2 * Real.sin x^2 := by
  have h := strictConcaveOn_sin_Icc.2
    (show x ∈ Set.Icc 0 Real.pi from ⟨pos.le, range.le⟩)
    (show (0 : ℝ) ∈ Set.Icc 0 Real.pi from ⟨le_rfl, Real.pi_pos.le⟩)
    pos.ne' hs (sub_pos.mpr small) (by ring)
  have lt : s*Real.sin x < Real.sin (s*x) := by simpa [smul_eq_mul] using h
  have hp := mul_pos hs (Real.sin_pos_of_pos_of_lt_pi pos range)
  nlinarith [mul_pos (sub_pos.mpr lt) (add_pos (hp.trans lt) hp)]

/-- At equal coordinate separation the latitude has greater two-point
fidelity than the equator. Populations a,b satisfy 4ab = sin² θ. -/
theorem differentRays (a b s x : ℝ) (norm : a+b = 1) (pop : 4*a*b = s^2)
    (hs : 0 < s) (small : s < 1) (pos : 0 < x) (range : x < Real.pi) :
    1 - Real.sin (s*x)^2 <
    (a+b*Real.cos (2*x))^2 + (b*Real.sin (2*x))^2 := by
  rw [latitudeOverlap a b x norm, pop]
  exact latitudeSeparation s x hs small pos range

end Gravity.Probes
