module
public import Gravity.Canonical
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

noncomputable section
@[expose] public section
namespace Gravity.Variation

open MeasureTheory
open scoped ContDiff

abbrev Chart := Fin 4 → ℝ
abbrev Field := Chart → Fin 4 → Fin 4 → ℝ

/-- The integrand of the bulk metric variation after removing the boundary term,
contracted against a constant dyad. The symmetric part suffices for symmetric fields. -/
def pairing (R g T : Field) (s volume : Chart → ℝ) (B Λ : ℝ) (u v : Fin 4 → ℝ)
    (x : Chart) : ℝ :=
  volume x * ∑ i, ∑ j,
    (B*(R x i j - s x/2*g x i j + Λ*g x i j) - T x i j/2)*u i*v j

/-- Localization on a four-dimensional chart. The hypothesis is an integral
against arbitrary compactly supported smooth tests, with the volume factor retained.
This does not assume a vanishing pointwise Euler density. -/
theorem weakToEinstein (μ : Measure Chart) [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (R g T : Field) (s volume : Chart → ℝ) (B Λ κ : ℝ)
    (unit : 2*B*κ = 1) (pos : ∀ x, 0 < volume x)
    (regular : ∀ u v, Continuous (pairing R g T s volume B Λ u v))
    (stationary : ∀ (u v : Fin 4 → ℝ) (φ : Chart → ℝ), ContDiff ℝ ∞ φ →
      HasCompactSupport φ → ∫ x, φ x * pairing R g T s volume B Λ u v x ∂μ = 0) :
    ∀ x i j, R x i j - s x/2*g x i j + Λ*g x i j = κ*T x i j := by
  intro x
  apply Canonical.fieldEquation (R x) (g x) (T x) (s x) Λ B κ unit
  intro u v
  have h : pairing R g T s volume B Λ u v =ᵐ[μ] (fun _ => 0) :=
    ae_eq_zero_of_integral_contDiff_smul_eq_zero (regular u v).locallyIntegrable
      (stationary u v)
  have eq := congrFun (Measure.eq_of_ae_eq h (regular u v) continuous_const) x
  exact (mul_eq_zero.mp eq).resolve_left (pos x).ne'

/-- Variation of the local density. Here d is minus the determinant of the inverse
metric. The input derivative uses Jacobi's formula, r' splits into the Ricci contraction
and a divergence, and m' defines the stress tensor. -/
theorem bulkDerivative (d r m : ℝ → ℝ) (B Λ trace ric div stress : ℝ)
    (pos : 0 < d 0) (dd : HasDerivAt d (d 0 * trace) 0)
    (dr : HasDerivAt r (ric + div) 0)
    (dm : HasDerivAt m (-(Real.sqrt (d 0))⁻¹*stress/2) 0) :
    HasDerivAt (fun t => B*(Real.sqrt (d t))⁻¹*(r t-2*Λ) + m t)
      ((Real.sqrt (d 0))⁻¹*(B*(ric-r 0/2*trace+Λ*trace)-stress/2+B*div)) 0 := by
  have hs := Real.sqrt_pos.mpr pos
  have h := (dd.sqrt pos.ne').inv hs.ne'
  convert (((h.const_mul B).mul (dr.sub_const (2*Λ))).add dm) using 1
  simp only [Pi.inv_apply]
  field_simp
  rw [Real.sq_sqrt pos.le]
  ring

end Gravity.Variation
