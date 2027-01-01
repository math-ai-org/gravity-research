module
public import Gravity.ClockEinsteinLower

/-! The momentum readout is the covariant divergence of the mixed
momentum density plus the scalar current. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion.Space
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff Matrix Matrix.Norms.Operator
open Potential
open Jet (smooth Triple Quad)
open Gravity.ClockRecursion.Potential.Normal (Γ ricci compatible gammaSym)
variable {f d : Patch → Site} {x : Patch} {p : Site}

variable {P : Patch → X} (a : Honest f) (h : (metric (f x).1).PosDef) (v : ContDiff ℝ ∞ P)

include a h v
theorem lowerMomentum (j : I) :
    Reading.admMomentum (f x) P x j =
      -2 * momentumDiv f P x j + P x 6 * (f x).2.1.2 j := by
  have e : (∑ i, ∑ k, Jet.lower (f x).2.1.1 j i k * density (P x) i k) =
      ∑ l, metric (f x).1 j l * ∑ i, ∑ k, Γ (f x) l i k * density (P x) i k := by
    simp only [Finset.mul_sum]
    conv_rhs => rw [shuffleThree]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by
      rw [← qGamma h,Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
  rw [Reading.admMomentum]
  congr 2
  simp only [momentumDiv,corrected a h v,
    Finset.sum_add_distrib,Reading.divDensity,mul_add,e]
  conv_rhs => lhs; rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

omit a h v in
theorem scaledDensity {B : ℝ} {u w p : X}
    (e : (metric u).PosDef)
    (r : density p = TorusADMFlux.momentum B (metric u) (curvature w)) :
    density p * metric u = (volumeAt u * B) • (shape u w - (shape u w).trace • (1 : Mat)) := by
  rw [mul_smul,← mixedFormula e r,mixed,smul_inv_smul₀ (show volumeAt u ≠ 0 from (Real.sqrt_pos.mpr e.det_pos).ne')]

end Gravity.ClockRecursion.Space
