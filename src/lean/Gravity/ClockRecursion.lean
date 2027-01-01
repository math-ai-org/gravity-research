module
public import Gravity.ClockKinetic
public import Mathlib.Analysis.Analytic.Uniqueness

/-! Appendix J.1. The recurrence is for the difference of two velocity
expansions, indexed by half the degree. Spatial jets of the background
are kept separate from the independently variable first velocity jets. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion

open ClockKinetic Filter Topology

/-- Apply to the double bracket minus the spatial generator. -/
theorem oddDefect {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (op : IsOpen U) (con : IsPreconnected U) (hz : 0 ∈ U)
    {D : E → ℝ} (odd : ∀ x ∈ U, D (-x) = -D x)
    (config : ∀ x ∈ U, HasFDerivAt D (0 : E →L[ℝ] ℝ) x) : ∀ x ∈ U, D x = 0 := by
  intro x hx
  have h := odd 0 hz
  rw [neg_zero] at h
  rw [op.is_const_of_fderiv_eq_zero (𝕜 := ℝ) con
    (fun z h => (config z h).differentiableAt.differentiableWithinAt)
    (fun z h => (config z h).fderiv) hx hz]
  linarith

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- In a normal frame, 2K applied to the velocity polynomial is its
symmetric tensor derivative. The scalar derivative is V. -/
def divergence (d : B → I → B) (u : B → I → ℝ) (L : B → X → ℝ)
    (z : B) (x : X) (T : I → X) (i : I) :=
  2 * (∑ j, (fderiv ℝ (fun y => K (L y) i j x) z (d z j) +
    fderiv ℝ (K (L z) i j) x (T j))) - V (L z) x * u z i

/-- Varying just one spatial derivative eliminates all the background
terms. In particular the mixed tensor-scalar Hessian must vanish. -/
theorem velocityKernel {d : B → I → B} {u : B → I → ℝ} {L : B → X → ℝ}
    (kernel : ∀ z x T i, divergence d u L z x T i = 0) (z : B) (i j : I) (x : X) :
    fderiv ℝ (K (L z) i j) x = 0 := by
  ext v
  have t := kernel z x (fun k => if k = j then v else 0) i
  have s := kernel z x 0 i
  simp only [divergence, Finset.sum_add_distrib] at t s
  simp [apply_ite] at t s
  change fderiv ℝ (K (L z) i j) x v = 0
  linarith

/-- Injectivity on even positive-degree terms. Dense scalar gradients
and continuity handle backgrounds on which the scalar is constant. -/
theorem injectiveStep {d : B → I → B} {u : B → I → ℝ} {L : B → X → ℝ}
    (dense : Dense {z | ∃ i, u z i ≠ 0})
    (smooth : ∀ z, Differentiable ℝ (L z))
    (dk : ∀ z i j, Differentiable ℝ (K (L z) i j))
    (dv : ∀ x, Continuous fun z => V (L z) x)
    (even : ∀ z x, L z (-x) = L z x) (zero : ∀ z, L z 0 = 0)
    (kernel : ∀ z x T i, divergence d u L z x T i = 0) : L = 0 := by
  have vanish (z : B) (i j : I) (x : X) : K (L z) i j x = 0 := by
    rw [is_const_of_fderiv_eq_zero (dk z i j) (velocityKernel kernel z i j) x 0]
    simp [K, evenOrigin (smooth z 0) (Eventually.of_forall (even z))]
  have scalar (z : B) (x : X) : V (L z) x = 0 := by
    have sub : {y | ∃ i, u y i ≠ 0} ⊆ {y | V (L y) x = 0} := by
      rintro y ⟨i, hi⟩
      have h := kernel y x 0 i
      have flat (j : I) : (fun w => K (L w) i j x) = fun _ => 0 :=
        funext fun w => vanish w i j x
      simpa [divergence, flat, hi] using h
    exact closure_minimal sub (isClosed_eq (dv x) continuous_const) (dense z)
  funext z x
  have nil (v : X) : fderiv ℝ (L z) v = 0 := by
    have coord (a : Fin 7) : fderiv ℝ (L z) v (axis a) = 0 := by
      have t (i j : I) : fderiv ℝ (L z) v (axis (slot i j)) = 0 := by
        have h := vanish z i j v
        by_cases he : i = j <;> simpa [K, he] using h
      fin_cases a
      · exact t 0 0
      · exact t 1 1
      · exact t 2 2
      · exact t 0 1
      · exact t 0 2
      · exact t 1 2
      · exact scalar z v
    ext h
    have expansion : h = ∑ a, h a • axis a := by
      funext i
      simp [Finset.sum_apply, axis, Pi.single_apply]
    rw [expansion, map_sum]
    simp [coord]
  exact (is_const_of_fderiv_eq_zero (smooth z) nil x 0).trans (zero z)

/-- The lower degree variation need only send the zero polynomial to
zero. Its actual value on nonzero polynomials never enters uniqueness. -/
theorem recursion {d : B → I → B} {u : B → I → ℝ}
    (dense : Dense {z | ∃ i, u z i ≠ 0})
    (L : ℕ → B → X → ℝ)
    (source : ℕ → (B → X → ℝ) → B → X → (I → X) → I → ℝ)
    (linearZero : ∀ n, source n 0 = 0)
    (start : L 0 = 0)
    (regular : ∀ n, (∀ z, Differentiable ℝ (L (n+1) z)) ∧
      (∀ z i j, Differentiable ℝ (K (L (n+1) z) i j)) ∧
      (∀ x, Continuous fun z => V (L (n+1) z) x))
    (hom : ∀ (n : ℕ) z (t : ℝ) x, L (n+1) z (t • x) = t^(2*(n+1))*L (n+1) z x)
    (closing : ∀ n, divergence d u (L (n+1)) = source n (L n)) : ∀ n, L n = 0 := by
  intro n
  induction n with
  | zero => exact start
  | succ n ih =>
    obtain ⟨dl, dk, dv⟩ := regular n
    apply injectiveStep (d := d) dense dl dk dv
    · intro z x
      simpa [pow_mul] using hom n z (-1) x
    · intro z
      simpa using hom n z 0 0
    · intro z x T i
      rw [closing n, ih, linearZero]
      rfl

/-- Momenta dual to the independent velocity coordinates. -/
def momentum (L : X → ℝ) (x : X) : X := fun a => fderiv ℝ L x (axis a)

def dual (L H : X → ℝ) : Prop :=
  ∀ᶠ x in 𝓝 (0 : X), H (momentum L x) = (∑ a, momentum L x a * x a) - L x

/-- Continue equality of the Legendre transforms from a local velocity
series. Only the first momentum map needs a local right inverse. -/
theorem recover {U : Set X} (con : IsPreconnected U) (hz : 0 ∈ U)
    {H G L M : X → ℝ} (ha : AnalyticOnNhd ℝ H U) (ga : AnalyticOnNhd ℝ G U)
    (lh : dual L H) (mg : dual M G)
    (v : X → X) (near : Tendsto v (𝓝 0) (𝓝 0))
    (inverse : ∀ᶠ p in 𝓝 (0 : X), momentum L (v p) = p)
    (eq : L =ᶠ[𝓝 0] M) : Set.EqOn H G U := by
  apply ha.eqOn_of_preconnected_of_eventuallyEq ga con hz
  have same : momentum L =ᶠ[𝓝 0] momentum M := by
    filter_upwards [eq.fderiv (𝕜 := ℝ)] with y hy
    unfold momentum
    rw [hy]
  filter_upwards [inverse, near.eventually lh, near.eventually mg,
    near.eventually eq, near.eventually same] with p hp h g e s
  rw [← s, hp] at g
  rw [hp, e] at h
  exact h.trans g.symm

/-- From the matched degree-zero densities and the degree equations to
equality throughout the connected analytic momentum domain. -/
theorem uniqueness {d : B → I → B} {u : B → I → ℝ}
    (dense : Dense {z | ∃ i, u z i ≠ 0})
    (D : ℕ → B → X → ℝ)
    (source : ℕ → (B → X → ℝ) → B → X → (I → X) → I → ℝ)
    (linearZero : ∀ n, source n 0 = 0) (start : D 0 = 0)
    (regular : ∀ n, (∀ z, Differentiable ℝ (D (n+1) z)) ∧
      (∀ z i j, Differentiable ℝ (K (D (n+1) z) i j)) ∧
      (∀ x, Continuous fun z => V (D (n+1) z) x))
    (hom : ∀ (n : ℕ) z (t : ℝ) x, D (n+1) z (t • x) = t^(2*(n+1))*D (n+1) z x)
    (closing : ∀ n, divergence d u (D (n+1)) = source n (D n))
    {U : Set X} (con : IsPreconnected U) (hz : 0 ∈ U)
    {H G L M : X → ℝ} (ha : AnalyticOnNhd ℝ H U) (ga : AnalyticOnNhd ℝ G U)
    (lh : dual L H) (mg : dual M G)
    (v : X → X) (near : Tendsto v (𝓝 0) (𝓝 0))
    (inverse : ∀ᶠ p in 𝓝 (0 : X), momentum L (v p) = p) (z : B)
    (series : ∀ᶠ x in 𝓝 (0 : X), HasSum (fun n => D n z x) (L x - M x)) :
    Set.EqOn H G U := by
  apply recover con hz ha ga lh mg v near inverse
  have vanish := recursion dense D source linearZero start regular hom closing
  filter_upwards [series] with x hx
  apply sub_eq_zero.mp
  apply hx.unique
  simp only [vanish]
  exact hasSum_zero

end Gravity.ClockRecursion
