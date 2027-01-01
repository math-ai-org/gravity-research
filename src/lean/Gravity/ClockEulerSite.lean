module
public import Gravity.ClockEulerLine

/-! The curvature jet and the spatial derivative of the connection
agree whenever the data are derivatives of the displayed fields. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion.Space
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff Matrix Matrix.Norms.Operator
open Potential
open Jet (smooth Triple Quad)
variable {f d : Patch → Site} {x : Patch} {p : Site}

structure Honest (f : Patch → Site) : Prop where
  reg : ContDiff ℝ ∞ f
  data : ∀ x, derivatives (fun y => (f y).1) x = f x

theorem genuine {v : Patch → X} (h : ContDiff ℝ ∞ v) : Honest (derivatives v) :=
  ⟨prolong.regular v h,fun _ => rfl⟩

def fixed (p : Site) : Geometry where
  Γ _ := Normal.Γ p
  u _ := raisedGrad p
  regular := contDiff_const
  smooth := contDiff_const

namespace Honest
variable (a : Honest f)
include a

theorem linear (b : Honest d) (t : ℝ) : Honest (fun y => f y + t • d y) := by
  refine ⟨a.reg.add (b.reg.const_smul t),fun x => ?_⟩
  change prolong.op ((fun y => (f y).1) + t • (fun y => (d y).1)) x = _
  rw [map_add,map_smul]
  exact congrArg₂ (· + ·) (a.data x) (congrArg (t • ·) (b.data x))

theorem g (x : Patch) (i j k : I) :
    partialD i (fun y => tensor (f y).1 j k) x = (f x).2.1.1 i j k := by
  have e := congrArg (fun p : Site => p.2.1.1 i j k) (a.data x)
  simpa only [derivatives,D_eq i (show smooth (field (slot j k) (fun y => (f y).1))
    from contDiff_pi.mp a.reg.fst _)] using! e

theorem s (x : Patch) (i : I) :
    partialD i (fun y => (f y).1 6) x = (f x).2.1.2 i := by
  have e := congrArg (fun p : Site => p.2.1.2 i) (a.data x)
  simpa only [derivatives,D_eq i (show smooth (field 6 (fun y => (f y).1))
    from contDiff_pi.mp a.reg.fst _)] using! e

theorem atSite (pos : (metric (f x).1).PosDef) : At f (fixed (f x)) x :=
  ⟨a.reg,pos,a.g x,a.s x,rfl,rfl⟩

theorem dg (x : Patch) (l i j k : I) :
    partialD l (fun y => (f y).2.1.1 i j k) x = (f x).2.2.1 l i j k := by
  have e := congrArg (fun p : Site => p.2.2.1 l i j k) (a.data x)
  have h : smooth (field (slot j k) (fun y => (f y).1)) := contDiff_pi.mp a.reg.fst _
  have u : (fun y => (f y).2.1.1 i j k) = D i (field (slot j k) (fun y => (f y).1)) := by
    rw [D_eq _ h]
    exact funext fun y => (a.g y i j k).symm
  rw [u,← D_eq l (regularD _ h)]
  exact e

theorem compatible (x : Patch) : Normal.compatible (f x) := by
  have t (y : Patch) (i : I) : sym ((f y).2.1.1 i) := by
    intro j k
    simp only [← a.g,tensor,swap j k]
  refine ⟨t x,fun l i j k => ?_⟩
  simp only [← a.dg,t _ i j k]

theorem lower (x : Patch) (l c i j : I) :
    HasDerivAt (fun t : ℝ => Jet.lower (f (x+t • dir l)).2.1.1 c i j)
      (Jet.lower ((f x).2.2.1 l) c i j) 0 := by
  have k (i j b : I) : HasDerivAt (fun t : ℝ => (f (x+t • dir l)).2.1.1 i j b)
      ((f x).2.2.1 l i j b) 0 := by
    rw [← a.dg]
    exact line (f := id) (x := x) (F := fun y => (f y).2.1.1 i j b)
      (by have h := a.reg.differentiable (by simp); fun_prop) (fun _ => dir l)
  exact ((k i c j).fun_add (k j c i)).fun_sub (k c i j)

end Honest
end Gravity.ClockRecursion.Space
