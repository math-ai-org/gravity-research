module
public import Gravity.ClockSpacetime

/-! The frame metric derivatives and scalar gradient agree with
the measured ones, using only the first Hamilton equation. -/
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

theorem metricEq (Z : History E) (π : E →L[ℝ] Site) (H : E → X → ℝ) (i j : Index) :
    Z.g π i j (t,x) = (Z.observer π H t x).metric4 i j := by
  cases i <;> cases j <;> rfl

theorem inverseEq (Z : History E) (π : E →L[ℝ] Site) (H : E → X → ℝ) (i j : Index) :
    Z.inv π i j (t,x) = (Z.observer π H t x).inv4 i j := by
  cases i <;> cases j <;> rfl

theorem bracketEq (Z : History E) (π : E →L[ℝ] Site) (H : E → X → ℝ) (i j k : Index) :
    Z.structureCoeff i j k (t,x) = (Z.observer π H t x).comm i j k := by
  cases i <;> cases j <;> cases k <;> rfl

theorem diffConst (Z : History E) (i : Index) (v : ℝ) (y : Event) :
    Z.diff i (fun _ => v) y = 0 := by
  cases i <;> simp [diff,partialD,rate]

namespace Solution
include a hx
theorem metricD (i j k : Index) :
    Z.diff i (Z.g π j k) (t,x) = (Z.observer π H t x).metricD i j k := by
  obtain _|j := j <;> obtain _|k := k
  · cases i <;> exact Z.diffConst _ (-1) (t,x)
  · cases i <;> exact Z.diffConst _ 0 (t,x)
  · cases i <;> exact Z.diffConst _ 0 (t,x)
  cases i with
  | none =>
    have e := (GraphLog.entry j k).hasFDerivAt.comp (t,x)
      ((a.metricRegular hx).differentiableAt (by simp)).hasFDerivAt
    have u := congrArg (fun D : Event →L[ℝ] ℝ => D (Z.normal t x)) e.fderiv
    change _ = Z.rate (Z.metricAt π) t x j k at u
    rw [(a.dynamics.1 x hx).1] at u
    exact u
  | some i =>
    have v := ((Reading.genuine a.tests).2 x hx).2
    have w := (contDiff_pi.mp v.smooth.fst (slot j k)).differentiable (by simp) x
    have u := congrArg (fun D : Patch →L[ℝ] ℝ => D (dir i)) (w.hasFDerivAt.const_mul 2).fderiv
    change _ = 2 * partialD i (fun y => Potential.tensor ((π ∘ (Z.state t).data) y).1 j k) x at u
    rw [v.G] at u
    exact u

theorem gradient (i : Index) :
    Z.diff i (Z.scalarAt π) (t,x) = (Z.observer π H t x).gradient i := by
  cases i with
  | none => exact (a.dynamics.1 x hx).2
  | some i => exact ((Reading.genuine a.tests).2 x hx).2.φ i

theorem connect (i j k : Index) :
    Z.connection π i j k (t,x) = (Z.observer π H t x).omega i j k := by
  simp only [connection,lower,bracket,inverseEq Z π H,bracketEq Z π H,metricEq Z π H,
    a.metricD hx,Observer.omega,Observer.koszul,Observer.bracket]

end Solution
end History
end Gravity.ClockRecursion.Space
