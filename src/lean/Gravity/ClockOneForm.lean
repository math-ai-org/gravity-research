module
public import Gravity.ClockProbeDerivative
public import Gravity.ClockSpatialTests

/-! Antisymmetrizing the derivative of the momentum translation
leaves a spatial derivative. This is the local boundary identity
before any spatial integration. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockTranslation
open TorusFrame (Components)
open TorusLocal (Point)
open TorusWave (d Axis)
open Filter Topology
open scoped ContDiff
variable {q e u v : Components} {A S : Components → ℝ}
  {x y z : ℝ → Components} {p a b : Point} {B : ℝ}

abbrev coords (p : Point) := p (some none)
abbrev grad (p : Point) (i : Axis) := p (d i)
abbrev D (A : Components → ℝ) := fderiv ℝ A
abbrev DD (A : Components → ℝ) := fderiv ℝ (D A)

def increment (A : Components → ℝ) (q e v w : Components) :=
  DD A q e v + D A q w

def wedge (A S : Components → ℝ) (q v u : Components) :=
  D A q v * D S q u - D A q u * D S q v

def change (A S : Components → ℝ) (q e v w u r : Components) :=
  increment A q e v w * D S q u + D A q v * increment S q e u r -
    (increment A q e u r * D S q v + D A q u * increment S q e v w)

theorem second (k : ContDiffAt ℝ ∞ A (x 0)) (h : HasDerivAt x e 0)
    (l : HasDerivAt y v 0) :
    HasDerivAt (fun t => D A (x t) (y t)) (increment A (x 0) e (y 0) v) 0 := by
  have c : DifferentiableAt ℝ (D A) (x 0) :=
    (k.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  exact (c.hasFDerivAt.comp_hasDerivAt 0 h).clm_apply l

theorem transport (k : ContDiffAt ℝ ∞ A (x 0)) (m : ContDiffAt ℝ ∞ S (x 0))
    (h : HasDerivAt x e 0) (l : HasDerivAt y v 0) (g : HasDerivAt z u 0) :
    HasDerivAt (fun t => wedge A S (x t) (y t) (z t))
      (change A S (x 0) e (y 0) v (z 0) u) 0 :=
  ((second k h l).fun_mul (second m h g)).sub ((second k h g).fun_mul (second m h l))

theorem closed (k : ContDiffAt ℝ ∞ A q) (m : ContDiffAt ℝ ∞ S q)
    (e v w u r : Components) :
    change A S q u v 0 e r - change A S q v u 0 e w =
      change A S q e v w u r := by
  have h (y z : Components) : DD A q y z = DD A q z y :=
    k.isSymmSndFDerivAt (by simp) y z
  have b (y z : Components) : DD S q y z = DD S q z y :=
    m.isSymmSndFDerivAt (by simp) y z
  simp only [change,increment,map_zero,h u v,h u e,h v e,b u v,b u e,b v e]
  ring

end Gravity.ClockTranslation
