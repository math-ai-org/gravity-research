module
public import Gravity.Variation

/-! Vary a symmetric inverse-metric component at fixed scalar. The determinant
and Ricci variation formulas (Jacobi and Palatini) are explicit inputs. -/
noncomputable section
@[expose] public section
namespace Gravity.ScalarVariation
open MeasureTheory Variation
open scoped ContDiff

/-- The metric is varied by t times a symmetric dyad. The scalar kinetic
contraction is exactly affine along this path. -/
def density (B w k : ℝ) (d r : ℝ → ℝ) (t : ℝ) :=
  (Real.sqrt (d t))⁻¹ * (B * r t - (w+t*k)/2)

theorem first (d r : ℝ → ℝ) (B w k trace ric div : ℝ)
    (pos : 0 < d 0) (dd : HasDerivAt d (d 0 * trace) 0)
    (dr : HasDerivAt r (ric + div) 0) :
    HasDerivAt (density B w k d r)
      ((Real.sqrt (d 0))⁻¹ * (B*(ric - r 0/2*trace) - (k-w/2*trace)/2 + B*div)) 0 := by
  have h := (dd.sqrt pos.ne').inv (Real.sqrt_pos.mpr pos).ne'
  have step := ((hasDerivAt_id' (0:ℝ)).mul_const k).const_add w
  unfold density
  convert h.mul ((dr.const_mul B).sub (step.div_const 2)) using 1
  simp only [Pi.inv_apply, Pi.sub_apply]
  field_simp
  rw [Real.sq_sqrt pos.le]
  ring

/-- One component of the ungauged variational problem. For each smooth
compact test, stationarity is required for the density itself, with a
separate vanishing flux integral. No stress or metric equation is supplied. -/
theorem component (μ : Measure Chart) [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (B g : ℝ) (unit : 2*B*g^2 = 1)
    (d R ric metric w p : Chart → ℝ)
    (pos : ∀ x, 0 < d x)
    (reg : Continuous (fun x => (Real.sqrt (d x))⁻¹ *
      (B*(ric x - R x/2*metric x) - (p x-w x/2*metric x)/2)))
    (vary : ∀ φ : Chart → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∃ (D S : Chart → ℝ → ℝ) (div : Chart → ℝ),
      (∀ x, D x 0 = d x ∧ S x 0 = R x ∧
        HasDerivAt (D x) (d x * (φ x * metric x)) 0 ∧
        HasDerivAt (S x) (φ x * ric x + div x) 0) ∧
      (Integrable (fun x => (Real.sqrt (d x))⁻¹ * (B * div x)) μ) ∧
      (∫ x, (Real.sqrt (d x))⁻¹ * (B * div x) ∂μ) = 0 ∧
      (∫ x, deriv (density B (w x) (φ x*p x) (D x) (S x)) 0 ∂μ) = 0) :
    ∀ x, ric x - R x/2*metric x = g^2 * (p x-w x/2*metric x) := by
  let F := fun x => (Real.sqrt (d x))⁻¹ *
      (B*(ric x - R x/2*metric x) - (p x-w x/2*metric x)/2)
  have weak (φ : Chart → ℝ) (h : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
      ∫ x, φ x • F x ∂μ = 0 := by
    obtain ⟨D,S,V,jet,integrable,flux,stationary⟩ := vary φ h hc
    have eq (x : Chart) : deriv (density B (w x) (φ x*p x) (D x) (S x)) 0 =
        φ x • F x + (Real.sqrt (d x))⁻¹ * (B * V x) := by
      obtain ⟨hd,hr,hD,hS⟩ := jet x
      rw [(first (D x) (S x) B _ _ (φ x*metric x) (φ x*ric x) (V x)
        (by rw [hd]; exact pos x) (by rw [hd]; exact hD) hS).deriv, hd, hr]
      simp only [F, smul_eq_mul]
      ring
    have int : Integrable (fun x => φ x • F x) μ :=
      (h.continuous.smul reg).integrable_of_hasCompactSupport hc.smul_right
    simp_rw [eq] at stationary
    rwa [integral_add int integrable, flux, add_zero] at stationary
  have ae : F =ᵐ[μ] (fun _ => 0) :=
    ae_eq_zero_of_integral_contDiff_smul_eq_zero reg.locallyIntegrable weak
  intro x
  have zero := congrFun (Measure.eq_of_ae_eq ae reg continuous_const) x
  have eq := (mul_eq_zero.mp zero).resolve_left (inv_ne_zero (Real.sqrt_pos.mpr (pos x)).ne')
  linear_combination 2*g^2*eq - (ric x-R x/2*metric x)*unit

end Gravity.ScalarVariation
