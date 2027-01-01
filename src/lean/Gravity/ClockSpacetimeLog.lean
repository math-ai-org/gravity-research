module
public import Gravity.ClockSpacetimeShift

/-! The normal derivative of the spatial connection trace follows
by commuting the two derivatives of log volume. -/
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
theorem normalTrace (j : I) :
    let z := Z.observer π H t x
    (∑ i, Z.diff none (Z.connection π (some i) (some j) (some i)) (t,x)) =
      (∑ i, z.slope j i i) + (∑ i, partialD j (fun y => Z.shear t y i i) x) +
      z.accel j * (z.W.trace + z.shift.trace) + ∑ k, z.shift k j * z.logD k := by
  intro z
  have v := r.self_of_nhds
  have h := commuteFrame hx r (v.logSmooth hx) j
  rw [v.normalLog hx] at h
  simp only [v.spatialLog hx] at h
  have l := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    along (shapeDiff hx r m i i) j).fun_add (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    along (shiftDiff hx r i i) j)
  have e := h.unique (show HasDerivAt _ _ _ from
    l.congr_of_eventuallyEq (by
      have t : Tendsto (fun s : ℝ => x+s • dir j) (𝓝 0) (𝓝 x) := by
        have c : Continuous (fun s : ℝ => x+s • dir j) := by fun_prop
        simpa using c.tendsto 0
      filter_upwards [t.eventually (v.openPatch.eventually_mem hx)] with s hs
      exact v.normalLog hs))
  simp only [shapeD hx r m] at e
  rw [traceConnection hx r]
  exact (sub_eq_iff_eq_add.mp e).trans (add_assoc _ _ _).symm

theorem shiftSlot (i j : I) :
    Z.diff (some i) (Z.connection π none (some j) (some i)) (t,x) =
      (Z.observer π H t x).slope i i j + partialD i (fun y => Z.shear t y i j) x := by
  rw [transfer hx r (some i) none (some j) (some i)
    (L := fun y => Z.shapeAt π H y i j + Z.shear y.1 y.2 i j)
    (fun s y v h => (Z.observer π H s y).shiftTerm (v.honestSite h).2.2 j i)]
  rw [← shapeD hx r m]
  exact congrArg (fun L : Patch →L[ℝ] ℝ => L (dir i))
    ((shapeDiff hx r m i j).hasFDerivAt.fun_add (shiftDiff hx r i j).hasFDerivAt).fderiv

end Solution
end History
end Gravity.ClockRecursion.Space
