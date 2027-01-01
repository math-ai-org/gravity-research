module
public import Gravity.ClockSpacetimeRegion

/-! Spatial and mixed curvature contractions directly from the
derivatives of the Levi-Civita connection on the history. -/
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

theorem spaceConnection (i j k l : I) :
    Z.diff (some i) (Z.connection π (some j) (some k) (some l)) (t,x) =
      (Z.observer π H t x).spatialD i l j k := by
  have v := r.self_of_nhds
  have u := transfer hx r (some i) (some j) (some k) (some l)
    (L := fun y => Γ (Z.site π y) l j k)
    (fun t y a h => (Z.observer π H t y).intrinsic (a.honestSite h).1 j k l)
  rw [u,diff]
  have eq : (fun y => Γ (Z.site π (t,y)) l j k) =ᶠ[𝓝 x]
      fun y => Γ (Space.fields π (Z.state t).data y) l j k := by
    filter_upwards [v.openPatch.mem_nhds hx] with y hy
    rw [v.contact y hy]
  have g := honest π ((Z.state t).chart.smooth 0)
  have p : (metric (Space.fields π (Z.state t).data x).1).PosDef :=
    (v.contact x hx).symm ▸ (v.honestSite hx).2.2
  have b := connectionD (f := Space.fields π (Z.state t).data) g p i l j k
  rw [v.contact x hx] at b
  refine Eq.trans ?_ b
  exact congrArg (fun L : Patch →L[ℝ] ℝ => L (dir i)) eq.fderiv_eq

theorem spatialSlot (i j k l : I) :
    Z.riemann π (some i) (some j) (some k) (some l) (t,x) =
      (Z.observer π H t x).side i j k l := by
  rw [r.self_of_nhds.component hx,spaceConnection hx r,spaceConnection hx r]
  rfl

include m
theorem derivativeW (i j k : I) :
    Z.diff (some i) (Z.connection π (some j) none (some k)) (t,x) =
      (Z.observer π H t x).slope i k j := by
  have u := transfer hx r (some i) (some j) none (some k)
    (L := fun y => Z.shapeAt π H y k j) (fun s y _ _ => (Z.observer π H s y).shapeTerm j k)
  rw [u]
  have c : DifferentiableAt ℝ (fun y : Patch => (t,y)) x := by fun_prop
  have d := ((r.self_of_nhds.shapeRegular hx m).differentiableAt (by simp)).comp x c
  exact congrArg (fun L : Patch →L[ℝ] ℝ => L (dir i))
    ((GraphLog.entry k j).hasFDerivAt.comp x d.hasFDerivAt).fderiv

theorem mixedSlot (i j k : I) :
    Z.riemann π (some i) (some j) none (some k) (t,x) =
      (Z.observer π H t x).crossR i j k := by
  rw [r.self_of_nhds.component hx,derivativeW hx r m,derivativeW hx r m]
  rfl

end Solution
end History
end Gravity.ClockRecursion.Space
