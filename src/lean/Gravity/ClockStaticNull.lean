module
public import Gravity.ClockStaticLimit
public import Gravity.ClockLocalTests

/-! Vanishing on locally supported tests extends to the projected
basis by continuity of each of the two Hamiltonian vectors. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockStatic
open Filter Set Topology MeasureTheory
open TorusModes TorusParseval TorusFrame TorusContinuous
open ClockLocal (Jet jet)
open TorusCoefficients (average)
open TorusTail (smoother)
open TorusGraph (Slot)
open TorusRegularPath (Smooth)
open ClockSource
open scoped RealInnerProductSpace ContDiff
variable {s : ℕ} (h : 6 ≤ s) {F : Jet → ℝ} {x : Phase}
variable (U : Set Torus)

def ClosedAt (h : 6 ≤ s) (F : Jet → ℝ) (x : Phase) (U : Set Torus) :=
  ∀ v ∈ localTests U, ∀ w ∈ localTests U, bracket h F x v w = 0

theorem null (a : ClosedAt h F x U) (i j : Label) :
    bracket h F x (direction U i) (direction U j) = 0 := by
  have b (v) (hv : v ∈ localTests U) :
      bracket h F x v (direction U j) = 0 :=
    extend U (f := (symplectic 0 (impulse h F x v)).comp (impulse h F x))
      (a v hv) (lower 6 (TorusEquation.basis j))
  exact extend U (f := ((symplectic 0).flip (impulse h F x (direction U j))).comp
    (impulse h F x)) b (lower 6 (TorusEquation.basis i))

end Gravity.ClockStatic
