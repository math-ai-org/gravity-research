module
public import Gravity.ClockSpacetimeSwap

/-! Reverse the mixed indices by computing the second curvature
contraction. Symmetry of the spacetime Ricci tensor is not an input. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion.Space
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff Matrix Matrix.Norms.Operator
open Potential
open Jet (smooth Triple Quad)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {π : E →L[ℝ] Site} {J : Prolongation E} {F : Potential.Normal.Polynomial}
  {H : E → X → ℝ} {Ω : Set E} {W : Set (E × X)}
  {O : Set Patch} {t : ℝ} {x : Patch}

namespace History
variable {Z : History E} (a : Z.Solution π J H W O t) (hx : x ∈ O)

open Gravity.ClockRecursion.Potential.Normal (Γ)
variable (r : ∀ᶠ u in 𝓝 t, Z.Solution π J H W O u)
variable (m : Model π F H Ω W)
namespace Solution
include hx r

include m
theorem swapped (j : I) :
    Z.ric π (some j) none (t,x) = (Z.observer π H t x).vectorRicci j := by
  let z := Z.observer π H t x
  have a := r.self_of_nhds
  have s : Potential.Normal.compatible z.site := (a.honestSite hx).1
  have p : z.q.PosDef := (a.honestSite hx).2.2
  have e (i) : Z.riemann π (some i) none (some j) (some i) (t,x) =
      z.slope i i j + partialD i (fun y => Z.shear t y i j) x -
      Z.diff none (Z.connection π (some i) (some j) (some i)) (t,x) + z.order i j := by
    rw [a.component hx,shiftSlot hx r m]
    simp only [Observer.order,Observer.component,sub_zero,zero_add]
    rfl
  have d : (∑ i, partialD i (fun y => Z.shear t y i j) x) +
      (∑ i, z.accel i * z.shift i j) =
      (∑ i, partialD j (fun y => Z.shear t y i i) x) + z.accel j * z.shift.trace := by
    simp only [Matrix.trace,Matrix.diag_apply,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => a.shiftRule hx i j i
  have v : z.vectorRicci j =
      (∑ i, z.slope i i j) - (∑ i, z.slope j i i) + ∑ i, z.product i j := by
    simp only [Observer.vectorRicci,z.mixedR s,Finset.sum_add_distrib,
      Finset.sum_sub_distrib,Observer.product]
  rw [ric,Fintype.sum_option,same,zero_add,v]
  simp only [e,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw [z.correction s p,normalTrace hx r m]
  dsimp only [z] at d ⊢
  linear_combination d

theorem literal (i j : Index) :
    Z.ric π i j (t,x) = (Z.observer π H t x).ricci4 i j := by
  cases i <;> cases j
  · exact timeRicci hx r m
  · exact vector hx r m _
  · exact swapped hx r m _
  · exact spatialRicci hx r _ _ m

end Solution
end History
end Gravity.ClockRecursion.Space
