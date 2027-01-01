module
public import Gravity.ClockEinsteinForce

/-! Geometry in the frame n = (∂t − βⁱ∂i)/N, eᵢ = ∂i.
The normal is the none index. No restriction is made on the spatial
gradient of the lapse or on the derivative of the shift. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion.Space
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff Matrix Matrix.Norms.Operator
open Potential
open Jet (smooth Triple Quad)
open Gravity.ClockRecursion.Potential.Normal (Γ ricci compatible gammaSym)

abbrev Index := Option I

structure Observer where
  site : Site
  velocity : X
  bend : X
  shift : Mat
  accel : I → ℝ
  da : I → I → ℝ
  slope : I → Mat

namespace Observer
variable (z : Observer)

def q := metric z.site.1
def A := z.q⁻¹
def K := curvature z.velocity
def W := z.A * z.K

def metric4 : Index → Index → ℝ
  | none, none => -1
  | some i, some j => z.q i j
  | _, _ => 0

def inv4 : Index → Index → ℝ
  | none, none => -1
  | some i, some j => z.A i j
  | _, _ => 0

def normalQ := (2:ℝ) • z.K + z.shiftᵀ * z.q + z.q * z.shift

def metricD : Index → Index → Index → ℝ
  | none, some i, some j => z.normalQ i j
  | some k, some i, some j => 2 * z.site.2.1.1 k i j
  | _, _, _ => 0

def comm : Index → Index → Index → ℝ
  | none, some i, none => z.accel i
  | none, some i, some j => z.shift j i
  | some i, none, none => -z.accel i
  | some i, none, some j => -z.shift j i
  | _, _, _ => 0

def bracket (a b c : Index) := ∑ j, z.comm a b j * z.metric4 j c

def koszul (a b c : Index) :=
  (z.metricD a b c + z.metricD b c a - z.metricD c a b -
    z.bracket b c a + z.bracket c a b + z.bracket a b c) / 2

def omega (a b c : Index) := ∑ j, z.inv4 c j * z.koszul a b j

theorem qSym (i j : I) : z.q i j = z.q j i := by
  exact congrArg (fun M : Mat => M j i) (metricSym z.site.1)

theorem kSym (i j : I) : z.K i j = z.K j i := symmetric _ _ _

theorem br (i j : I) :
    z.bracket none (some i) (some j) = (z.q * z.shift) j i := by
  simp only [bracket,Fintype.sum_option,comm,metric4,mul_zero,zero_add,Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [qSym z k j,mul_comm]

theorem rb (i j : I) :
    z.bracket (some i) none (some j) = -(z.q * z.shift) j i := by
  rw [← br]
  simp [bracket,Fintype.sum_option,comm,metric4,Finset.sum_neg_distrib]

theorem normalEntry (i j : I) : z.normalQ i j =
    2 * z.K i j + (z.q * z.shift) j i + (z.q * z.shift) i j := by
  have e : z.shiftᵀ * z.q = (z.q * z.shift)ᵀ := by
    rw [Matrix.transpose_mul,show z.qᵀ = z.q from metricSym _]
  rw [normalQ,e]
  rfl

end Observer
end Gravity.ClockRecursion.Space
