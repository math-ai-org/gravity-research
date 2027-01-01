module
public import Gravity.ClockDegreeTensor

/-! At nonzero scalar gradient, the tensor components, the scalar
component and the value at rest fix the entire velocity polynomial. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
open Jet (Triple)
variable {N M : Patch → ℝ}

namespace Geometry
variable (g : Geometry) {L : B × X → ℝ} {b : Patch → B} {O : Set Patch}
  (d : ContDiff ℝ ∞ b) (s : ∀ x v, ContDiffAt ℝ ∞ L (b x,v))

include d s in
theorem inject (h : g.silent L b O) (op : IsOpen O) {x : Patch} (hx : x ∈ O)
    (parity : ∀ y v, L (b y,-v) = L (b y,v)) (live : ∃ i, g.u x i ≠ 0)
    (v : X) : L (b x,v) = L (b x,0) := by
  let f := fun w : X => L (b x,w)
  have df : Differentiable ℝ f := fun w =>
    ((s x w).comp w (f := fun y : X => (b x,y))
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have nil (w : X) : fderiv ℝ f w = 0 := by
    apply coordinatesInjective
    rw [map_zero]
    funext i
    change fderiv ℝ (fun y : X => L (b x,y)) w (axis i) = 0
    rw [fiberDerivative (s x w)]
    change fderiv ℝ L (b x,w) (0,axis i) = 0
    have mat (j k : I) : fderiv ℝ L (b x,w) (0,axis (slot j k)) = 0 := by
      have e := g.noTensor d s parity h op hx w j k
      by_cases p : j = k <;> simpa [tensor,p] using e
    fin_cases i
    · exact mat 0 0
    · exact mat 1 1
    · exact mat 2 2
    · exact mat 0 1
    · exact mat 0 2
    · exact mat 1 2
    obtain ⟨k,r⟩ := live
    exact g.noMatter d s parity h op hx w k r
  exact is_const_of_fderiv_eq_zero df nil v 0

end Geometry
end Gravity.ClockRecursion
