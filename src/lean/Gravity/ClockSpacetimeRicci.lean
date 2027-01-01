module
public import Gravity.ClockSpacetimeTrace

/-! The normal and spatial Ricci blocks as literal contractions
of the curvature obtained from the history. -/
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

theorem accelerationD (i : I) :
    Z.diff (some i) (Z.connection π none none (some i)) (t,x) =
      (Z.observer π H t x).dUp i := by
  have v := r.self_of_nhds
  have g := ((Reading.genuine v.tests).2 x hx).2
  have d (j) : DifferentiableAt ℝ (Z.tilt t j) x := by
    unfold tilt
    simp only [div_eq_mul_inv]
    exact ((Jet.pd v.lapse j).differentiable (by simp) x).fun_mul
      ((v.lapse.differentiable (by simp) x).inv (v.positive x hx).ne')
  rw [transfer hx r (some i) none none (some i)
    (L := fun y => ∑ j, upper (π (Z.data y)).1 i j * Z.tilt y.1 j y.2)
    (fun s y _ _ => (Z.observer π H s y).acceleration i)]
  change partialD i (fun y => ∑ j,
    upper ((π ∘ (Z.state t).data) y).1 i j * Z.tilt t j y) x = _
  rw [sumOne (fun j => (g.upperDiff i j).fun_mul (d j))]
  simp only [productAt (g.upperDiff i _) (d _),g.inverseD]
  rfl

omit hx r in
theorem same (Z : History E) (π : E →L[ℝ] Site) (i j k : Index) (y : Event) :
    Z.riemann π i i j k y = 0 := by
  cases i <;> simp [riemann,structureCoeff]

theorem spatialRicci (i j : I) (m : Model π F H Ω W) :
    Z.ric π (some i) (some j) (t,x) = (Z.observer π H t x).spaceRicci i j := by
  simp only [ric,Fintype.sum_option,tidalSlot hx r m,spatialSlot hx r,Observer.spaceRicci]

include m in
theorem timeRicci :
    Z.ric π none none (t,x) = (Z.observer π H t x).timeRicci := by
  have s := r.self_of_nhds.honestSite hx
  rw [ric,Fintype.sum_option,same,zero_add,
    ← (Z.observer π H t x).directNormal s.1 s.2.2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [r.self_of_nhds.component hx,accelerationD hx r,normalW hx r m]
  rfl

end Solution
end History
end Gravity.ClockRecursion.Space
