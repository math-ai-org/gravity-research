module
public import Gravity.ClockEulerScalar

/-! The first configuration derivative of the canonical Hamiltonian.
The two divergences are retained as functions on the whole slice. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion.Space
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff Matrix Matrix.Norms.Operator
open Potential
open Jet (smooth Triple Quad)
open Gravity.ClockRecursion.Potential.Normal (Γ ricci compatible gammaSym)
variable {f d : Patch → Site} {x : Patch} {p : Site}
variable (a : Honest f) (b : Honest d) (h : (metric (f x).1).PosDef)
variable {N : Patch → ℝ} (n : smooth N)

def stress (B U : ℝ) (p : Site) (P : X) (N : Patch → ℝ) (x : Patch) (w : X) :=
  N x * volumeAt p.1 * (geoRate B p.1 P w + sourceRate U p P w) -
    B * force p N x w

def reaction (B U : ℝ) (p : Site) (P : X) (N : Patch → ℝ) (x : Patch) (w : X) :=
  stress B U p P N x w - volumeAt p.1 * drive p N x * w 6

theorem canonicalSplit (B U : ℝ) (p : Site) (P : X) :
    canonical B U p P =
      volumeAt p.1 * gravitational B p.1 P - B * weighted p + scalarEnergy U p P := by
  unfold canonical weighted scalarEnergy scalar
  ring

include a b h n
theorem configurationLine (B U : ℝ) (P : X) :
    HasDerivAt (fun t : ℝ => N x * canonical B U (f x + t • d x) P)
      (reaction B U (f x) P N x (d x).1 - B * div (surface f d N) x + div (flow f d N) x) 0 := by
  have g := (geoLine h P (d x).1 B).const_mul (N x)
  have y := ((g.fun_sub ((curvatureLine a b h n).const_mul B)).fun_add (scalarLine a b h n U P))
  convert y using 1
  · funext t
    rw [canonicalSplit,Prod.fst_add,Prod.smul_fst]
    ring
  unfold reaction stress
  ring

end Gravity.ClockRecursion.Space
