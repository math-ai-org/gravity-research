module
public import Gravity.ClockPrincipalAction
public import Gravity.ClockCurvedLapse

/-! Realize the value and symmetric first derivative of the lapse
commutator at any interior point of a patch. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff
open Jet (smooth adjoint partialGrad partialHess evaluate)

theorem translatePartial {f : Patch → ℝ} (s : smooth f) (x : Patch) (i : I) :
    partialD i (fun y => f (y-x)) = fun y => partialD i f (y-x) := by
  funext y
  have d := ((s.differentiable (by simp) (y-x)).hasFDerivAt.comp y
    ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const x))
  simp only [Function.comp_def,id_eq] at d
  unfold partialD
  rw [d.fderiv]
  simp

theorem realizedShift {O : Set Patch} (op : IsOpen O) {x : Patch} (hx : x ∈ O)
    (n : I → ℝ) (H : Matrix3) :
    ∃ N M, test O N ∧ test O M ∧ (∀ i, Y N M i x = n i) ∧
      (∀ i j, partialD j (Y N M i) x = Jet.symm H j i) := by
  obtain ⟨b,h,c,r,o⟩ := SpinSymbol.cutoff (K := {x}) isCompact_singleton op
    (singleton_subset_iff.mpr hx)
  let P := Jet.polynomial 0 n H
  let M := fun y => b y * P (y-x)
  have s : ContDiff ℝ ∞ P := by unfold P Jet.polynomial; fun_prop
  have m : test O M := by
    have hc : HasCompactSupport (b * fun y => P (y-x)) := c.mul_right
    refine ⟨by unfold M; fun_prop, hc,?_⟩
    intro z hz
    filter_upwards [o z hz] with y hy
    simp [M,hy]
  have v : b =ᶠ[𝓝 x] fun _ => 1 := r _ (mem_singleton _)
  have w : M =ᶠ[𝓝 x] fun y => P (y-x) := by
    filter_upwards [v] with y hy
    simp [M,hy]
  have eq (i : I) : Y b M i =ᶠ[𝓝 x] partialD i (fun y => P (y-x)) := by
    filter_upwards [v,v.fderiv (𝕜 := ℝ),w.fderiv (𝕜 := ℝ)] with y e de dm
    simp [Y,lapsePair,partialD,e,de,dm,dir]
  refine ⟨b,M,⟨h,c,o⟩,m,?_,?_⟩
  · intro i
    rw [(eq i).eq_of_nhds,translatePartial s]
    simp [P,Jet.partialPoly]
  intro i j
  have u := eq i
  rw [translatePartial s] at u
  have a : partialD j (Y b M i) x =
      partialD j (fun y => partialD i P (y-x)) x :=
    congrArg (fun l : Patch →L[ℝ] ℝ => l (dir j)) u.fderiv_eq
  simp only [a,translatePartial (Jet.pd s i),sub_self]
  exact Jet.hessPoly 0 n H i j

end Gravity.ClockRecursion
