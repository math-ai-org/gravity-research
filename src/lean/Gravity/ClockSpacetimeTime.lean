module
public import Gravity.ClockSpacetimeNormal

/-! Normal derivative of the measured mixed shape and the mixed
curvature coefficient along the unit normal. -/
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

include m in
theorem normalW (i j : I) :
    Z.diff none (Z.connection π (some j) none (some i)) (t,x) =
      (Z.observer π H t x).rateW i j := by
  rw [transfer hx r none (some j) none (some i) (L := fun y => Z.shapeAt π H y i j)
    (fun s y _ _ => (Z.observer π H s y).shapeTerm j i)]
  have v := r.self_of_nhds
  have k := (v.metricRegular hx).differentiableAt (by simp)
  have g := Z.lineD k
  rw [(v.dynamics.1 x hx).1] at g
  have y : HasDerivAt (Z.shapeAt π H ∘ Z.line t x) (Z.observer π H t x).rateW 0 :=
    (Z.observer π H t x).pathW (v.honestSite hx).2.2
      (Q := Z.metricAt π ∘ Z.line t x) (v := Z.vel H ∘ Z.line t x)
      (by simp [line,observer,Observer.q,metricAt]) (by simp [line,observer])
      g (Z.lineD ((v.velocity hx m).differentiableAt (by simp)))
  have d := (GraphLog.entry i j).hasFDerivAt.comp (t,x)
    ((v.shapeRegular hx m).differentiableAt (by simp)).hasFDerivAt
  exact (Z.lineD d.differentiableAt).unique ((GraphLog.entry i j).hasFDerivAt.comp_hasDerivAt 0 y)

theorem frameZero (i j : Index) :
    Z.diff i (Z.connection π j none none) (t,x) = 0 := by
  rw [transfer hx r i j none none (L := fun _ => 0) (fun s y _ _ => by
    cases j with
    | none => exact (Z.observer π H s y).zero
    | some j => exact (Z.observer π H s y).unit j)]
  exact Z.diffConst i 0 _

theorem timeSlot (j : I) : Z.riemann π none (some j) none none (t,x) = 0 := by
  let z := Z.observer π H t x
  rw [r.self_of_nhds.component hx,frameZero hx r,frameZero hx r]
  change z.component none (some j) none none 0 0 = _
  simp only [Observer.component,Fintype.sum_option,z.zero,z.unit,z.extrinsic,z.shapeTerm,
    z.acceleration,z.lapse,mul_zero,sub_zero,zero_add,Finset.sum_sub_distrib,Finset.sum_const_zero]
  have e : (∑ i, z.W i j * z.accel i) =
      ∑ i, (∑ k, z.A i k * z.accel k) * z.K j i := by
    simp only [Observer.W,Matrix.mul_apply,Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    have t : z.A k i = z.A i k := upperSym _ k i
    rw [t,z.kSym j i]
    ring
  rw [e,sub_self]

include m in
theorem vector (j : I) :
    Z.ric π none (some j) (t,x) = (Z.observer π H t x).vectorRicci j := by
  rw [ric,Fintype.sum_option,timeSlot hx r,zero_add]
  exact Finset.sum_congr rfl fun i _ => mixedSlot hx r m i j i

end Solution
end History
end Gravity.ClockRecursion.Space
