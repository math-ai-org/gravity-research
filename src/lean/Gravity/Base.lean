module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Instances.RealVectorSpace
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/- Auxiliary results shared by the differential and finite-dimensional models. -/
noncomputable section

@[expose] public section

namespace Gravity

/-- Integrating a scalar response on the whole real line. -/
theorem primitive {f g d : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (d x) x)
    (hg : ∀ x, HasDerivAt g (d x) x) (h0 : f 0 = g 0) : f = g := by
  have h (x : ℝ) : HasDerivAt (f - g) 0 x := by
    simpa using (hf x).sub (hg x)
  funext x
  have hx := is_const_of_deriv_eq_zero (fun y => (h y).differentiableAt)
    (fun y => (h y).deriv) x 0
  simpa [h0, sub_eq_zero] using hx

end Gravity
