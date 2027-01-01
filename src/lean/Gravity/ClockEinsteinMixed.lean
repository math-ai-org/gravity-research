module
public import Gravity.ClockEinsteinSlope

/-! The mixed Einstein equations follow from the momentum readouts.
The cosmological term vanishes in these components of the frame. -/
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

namespace Observer
variable {z : Observer} {B : ℝ} {S : Patch → Mat}

variable (c : Related z B f P S x)
include a h v c
theorem mixedProjection (j : I) :
    momentumDiv f P x j = volumeAt (f x).1 * B * z.vectorRicci j := by
  have s : compatible z.site := c.base.symm ▸ a.compatible x
  rw [z.codazzi s,momentumDiv]
  simp only [Related.along a h v c,c.read,← c.base,Finset.mul_sum,mul_sub]
  exact Finset.sum_congr rfl fun i _ => congrArg (_ - ·)
    (Finset.sum_congr rfl fun k _ => by ring)

theorem mixedEquation (U : ℝ) (l : P x 6 = volumeAt (f x).1 * z.velocity 6)
    (j : I) (k : Reading.admMomentum (f x) P x j = 0) :
    z.equations B U none (some j) ∧ z.equations B U (some j) none := by
  rw [lowerMomentum a h v,mixedProjection a h v c,l] at k
  have s := (volPos (p := f x) h).ne'
  simp only [equations,einstein,ricci4,metric4,matter,gradient,c.base,zero_mul,zero_div,
    sub_zero,mul_zero,add_zero]
  constructor <;> apply mul_left_cancel₀ s <;> linear_combination -k

end Observer
end Gravity.ClockRecursion.Space
