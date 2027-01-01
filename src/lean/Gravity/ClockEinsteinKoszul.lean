module
public import Gravity.ClockEinsteinFrame

/-! Compute the four connection blocks in the orthogonal frame. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion.Space
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff Matrix Matrix.Norms.Operator
open Potential
open Jet (smooth Triple Quad)
open Gravity.ClockRecursion.Potential.Normal (Γ ricci compatible gammaSym)

namespace Observer
variable (z : Observer) (s : compatible z.site) (p : z.q.PosDef)

theorem time (a b : Index) :
    z.omega a b none = -z.koszul a b none := by
  simp [omega,Fintype.sum_option,inv4]

theorem space (a b : Index) (k : I) :
    z.omega a b (some k) = ∑ l, z.A k l * z.koszul a b (some l) := by
  simp [omega,Fintype.sum_option,inv4]

theorem zero : z.omega none none none = 0 := by
  simp [time,koszul,bracket,comm,metric4,metricD]

theorem lapse (i : I) : z.omega none (some i) none = z.accel i := by
  simp [time,koszul,bracket,Fintype.sum_option,comm,metric4,metricD]

theorem unit (i : I) : z.omega (some i) none none = 0 := by
  simp [time,koszul,bracket,Fintype.sum_option,comm,metric4,metricD]

theorem spatialBracket (i j : I) (k : Index) :
    z.bracket (some i) (some j) k = 0 := by
  simp [bracket,comm]

theorem extrinsic (i j : I) : z.omega (some i) (some j) none = z.K i j := by
  rw [time,koszul,spatialBracket,br,rb]
  simp only [metricD,normalEntry]
  ring

theorem shapeTerm (i k : I) : z.omega (some i) none (some k) = z.W k i := by
  rw [space,W,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => congrArg (z.A k j * ·) ?_
  rw [koszul,spatialBracket,br,rb]
  simp only [metricD,normalEntry]
  ring

theorem acceleration (k : I) :
    z.omega none none (some k) = ∑ l, z.A k l * z.accel l := by
  rw [space]
  refine Finset.sum_congr rfl fun j _ => congrArg (z.A k j * ·) ?_
  simp [koszul,bracket,metric4,metricD,comm,Fintype.sum_option]

include p in
theorem shiftTerm (i k : I) :
    z.omega none (some i) (some k) = z.W k i + z.shift k i := by
  have c : z.A * (z.q * z.shift) = z.shift := by
    rw [← Matrix.mul_assoc,A,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr p.det_pos.ne'),
      one_mul]
  have e (j : I) : z.koszul none (some i) (some j) = z.K j i + (z.q*z.shift) j i := by
    rw [koszul,spatialBracket,br,rb]
    simp only [metricD,normalEntry,kSym z i j]
    ring
  rw [space]
  simp only [e,mul_add,Finset.sum_add_distrib]
  exact congrArg (z.W k i + ·) (congrArg (fun M : Mat => M k i) c)

include s in
theorem intrinsic (i j k : I) :
    z.omega (some i) (some j) (some k) = Γ z.site k i j := by
  rw [space]
  change _ = ∑ l, z.A k l * Jet.lower z.site.2.1.1 l i j
  refine Finset.sum_congr rfl fun l _ => congrArg (z.A k l * ·) ?_
  simp only [koszul,spatialBracket,metricD,Jet.lower,s.1 i j l]
  ring

end Observer
end Gravity.ClockRecursion.Space
