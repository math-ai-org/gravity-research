module
public import Gravity.ClockPotentialFields

/-! A linear spatial derivative on the test-function space. Its values
away from smooth functions never enter a configuration reading. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff
open Jet (smooth adjoint partialGrad partialHess evaluate Triple Second)

namespace Potential
open Jet (Spatial firstJet secondJet hessianJet gradientJet)

def tests : Submodule ℝ (Patch → ℝ) where
  carrier := {f | smooth f}
  zero_mem' := by
    change smooth (fun _ => 0)
    exact contDiff_const
  add_mem' := by
    intro f g h k
    change smooth f at h
    change smooth g at k
    exact h.add k
  smul_mem' := by
    intro t f h
    change smooth f at h
    exact ContDiff.const_smul t h

def onTests (i : I) : tests →ₗ[ℝ] (Patch → ℝ) where
  toFun η := partialD i η.val
  map_add' f g := by
    funext x
    have h : smooth f.val := f.property
    have d : smooth g.val := g.property
    have e := ((h.differentiable (by simp) x).hasFDerivAt.add
      (d.differentiable (by simp) x).hasFDerivAt).fderiv
    change fderiv ℝ (f.val+g.val) x (dir i) = _
    rw [e]
    rfl
  map_smul' t f := by
    funext x
    have h : smooth f.val := f.property
    have e := ((h.differentiable (by simp) x).hasFDerivAt.const_smul t).fderiv
    change fderiv ℝ (t • f.val) x (dir i) = _
    rw [e]
    rfl

def D (i : I) : (Patch → ℝ) →ₗ[ℝ] (Patch → ℝ) := (onTests i).exists_extend.choose

theorem D_eq (i : I) {f : Patch → ℝ} (h : smooth f) : D i f = partialD i f :=
  DFunLike.congr_fun (onTests i).exists_extend.choose_spec (⟨f,h⟩ : tests)

theorem regularD (i : I) {f : Patch → ℝ} (h : smooth f) : smooth (D i f) := by
  rw [D_eq i h]
  exact Jet.pd h i

theorem basisD (w : X) (η : Patch → ℝ) (k : Fin 7) (i : I) :
    D i (fun x => (η x • w) k) = w k • D i η := by
  have e : (fun x => (η x • w) k) = w k • η := by funext x; simp [mul_comm]
  rw [e,map_smul]

end Potential
end Gravity.ClockRecursion
