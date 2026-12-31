module

public import Gravity.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

noncomputable section
@[expose] public section
namespace Gravity.Readout
open Real Finset

/-- The common-ancilla degeneracy argument. The first two eigenvalues are
x and y. An independent ancilla has weights y/(x+y), x/(x+y). -/
theorem ancilla (x y Kx Ky U V : ℝ) (hx : 0 < x) (hy : 0 < y)
    (degenerate : x*(y/(x+y)) = y*(x/(x+y)) → Kx+U = Ky+V) :
    Kx-Ky = V-U := by
  have h := degenerate (by field_simp)
  linarith

/-- Concatenating three gaps gives the equation used in Information.logGap. -/
theorem gapLaw (g : ℝ → ℝ)
    (triple : ∀ x y z : ℝ, 0 < x → 0 < y → 0 < z →
      ∃ a b c : ℝ, g (x/y) = a-b ∧ g (y/z) = b-c ∧ g (x/z) = a-c)
    (r s : ℝ) (hr : 0 < r) (hs : 0 < s) : g (r*s) = g r+g s := by
  obtain ⟨a,b,c,u,v,w⟩ := triple (r*s) s 1 (by positivity) hs one_pos
  rw [mul_div_cancel_right₀ _ hs.ne'] at u
  simp only [div_one] at v w
  rw [u,v,w]; ring

/-- Real phase-pair contribution to the relative entropy, twice differentiated.
This starts *after* cyclically reducing the matrix logarithms to phase terms. -/
theorem phaseHessian (w d : ℝ) :
    let F := fun t : ℝ => w*(1-cos (t*d))
    deriv F 0 = 0 ∧ deriv (deriv F) 0 = w*d^2 := by
  dsimp only
  have e : deriv (fun t : ℝ => w*(1-cos (t*d))) = fun t => w*(sin (t*d)*d) := by
    funext t
    rw [(((hasDerivAt_id' t).mul_const d).cos.const_sub 1 |>.const_mul w).deriv]
    ring
  rw [e, (((hasDerivAt_id' (0:ℝ)).mul_const d).sin |>.mul_const d |>.const_mul w).deriv]
  simp [sq]

/-- Exchange the sums after pulling back by an arbitrary Jacobian. -/
theorem pullback {ι κ : Type} [Fintype ι] [Fintype κ]
    (b : ℝ) (θ : ι → ℝ) (J : ι → κ → ℝ) (dQ : κ → ℝ) :
    (∑ i, -b*θ i*(∑ k, J i k*dQ k)) =
    ∑ k, (∑ i, -b*θ i*J i k)*dQ k := by
  simp only [mul_sum, sum_mul, mul_assoc]
  rw [sum_comm]

end Gravity.Readout
