module
public import Gravity.SpinExtension
public import Mathlib.Analysis.ODE.Gronwall

/-! Scalar comparison for the filtered PDE. The symmetrizer estimates and
the kernel bounds are analytical inputs, separate from this argument. -/
noncomputable section
@[expose] public section
namespace Gravity.FilteredEnergy
open Set

/-- A scalar form of the commutator step. The gradient cost of the filtered
term is cancelled before using Grönwall, so there is no exponential in M. -/
theorem derivative (M c d C δ E E' x y : ℝ) (hm : 0 < M) (he : 0 ≤ E)
    (hx : |x| ≤ c/M * Real.sqrt E) (hy : |y| ≤ d*M * Real.sqrt E)
    (energy : |E'| ≤ C*E + |x*y| + δ^2) :
    |E'| ≤ (C+c*d)*E + δ^2 := by
  have prod := SpinExtension.filterBound M c d (Real.sqrt E) x y hm hx hy
  rw [Real.sq_sqrt he] at prod
  linarith

/-- Adding the squared consistency error absorbs the forcing term.
The input 'energy' is the unclosed differential estimate, not a bound on
the final error. Apply to t ↦ E(-t) for the other time direction. -/
theorem uniform (M c d C δ T : ℝ) (E E' x y : ℝ → ℝ)
    (hm : 0 < M) (hδ : 0 ≤ δ) (hk : 0 ≤ C+c*d)
    (pos : ∀ t ∈ Icc 0 T, 0 ≤ E t) (zero : E 0 ≤ δ^2)
    (ode : ∀ t ∈ Icc 0 T, HasDerivAt E (E' t) t)
    (comm : ∀ t ∈ Ico 0 T, |x t| ≤ c/M * Real.sqrt (E t))
    (grad : ∀ t ∈ Ico 0 T, |y t| ≤ d*M * Real.sqrt (E t))
    (energy : ∀ t ∈ Ico 0 T, |E' t| ≤ C*E t + |x t*y t| + δ^2)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    Real.sqrt (E t) ≤ δ * Real.sqrt (2 * Real.exp ((C+c*d+1)*T)) := by
  let F := fun s => E s + δ^2
  have hd (s : ℝ) (h : s ∈ Icc 0 T) : HasDerivAt F (E' s) s :=
    (ode s h).add_const _
  have hf : ContinuousOn F (Icc 0 T) :=
    fun s h => (hd s h).continuousAt.continuousWithinAt
  have ht0 : 0 ∈ Icc (0:ℝ) T := ⟨le_rfl,ht.1.trans ht.2⟩
  have val (s : ℝ) (h : s ∈ Icc 0 T) : ‖F s‖ = E s + δ^2 :=
    Real.norm_of_nonneg (add_nonneg (pos s h) (sq_nonneg _))
  have init : ‖F 0‖ ≤ 2*δ^2 := by rw [val _ ht0]; linarith
  have hb (s : ℝ) (h : s ∈ Ico 0 T) : ‖E' s‖ ≤ (C+c*d+1)*‖F s‖ + 0 := by
    have h' := Ico_subset_Icc_self h
    rw [val _ h', Real.norm_eq_abs]
    have he := pos s h'
    have hh := derivative M c d C δ _ _ _ _ hm he (comm s h) (grad s h) (energy s h)
    linarith [mul_nonneg hk (sq_nonneg δ)]
  have est := norm_le_gronwallBound_of_norm_deriv_right_le hf
    (fun s h => (hd s (Ico_subset_Icc_self h)).hasDerivWithinAt) init hb t ht
  rw [gronwallBound_ε0, sub_zero, val t ht] at est
  have inc := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2
    (show 0 ≤ C+c*d+1 by linarith))
  have fin : E t ≤ δ^2 * (2*Real.exp ((C+c*d+1)*T)) := by
    linarith [mul_le_mul_of_nonneg_left inc (sq_nonneg δ),sq_nonneg δ]
  simpa only [Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hδ] using Real.sqrt_le_sqrt fin

end Gravity.FilteredEnergy
