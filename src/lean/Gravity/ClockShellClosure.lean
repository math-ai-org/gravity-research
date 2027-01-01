module
public import Gravity.ClockShellShift
public import Gravity.ClockWaveTheorem

/-! The displacement law implies weak closure on shell. Conversely
one can test weak closure with the actual energy density in a local
normal frame. Choice of the extension has no bearing on the result. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockKinetic.Chart
open MeasureTheory Set Filter Topology
open scoped ContDiff Matrix Matrix.Norms.Operator
variable {q : Chart} {g : Metric} {φ : Patch → ℝ} {x : Patch} {f : X → ℝ}
  {Ω : Set X} {b c e U A Z : ℝ} {N M : Patch → ℝ}

theorem shiftVanishes (d : ∀ y ∈ q.patch, q.analytic g φ y)
    (a : ∀ y ∈ q.patch, q.geometric g φ y)
    (r : ∀ x ∈ q.patch, ∀ i, 2*q.div x i = q.mom x 6*q.raised φ x i)
    (n : test q.patch N) (m : test q.patch M) :
    (∫ x, q.spatial φ (Y N M) x) = 0 := by
  have b (i j) := (currentSmooth d n m i j)
  have t (i j) := boundaryZero (b i j).1 (b i j).2 j
  have k (i) : (∫ x, ∑ j, partialD j (q.current N M i j) x) = 0 := by
    rw [integral_finsetSum _ fun j _ => (t i j).1]
    simp only [fun j => (t i j).2,Finset.sum_const_zero]
  have e : q.spatial φ (Y N M) =
      fun x => 2 * ∑ i, ∑ j, partialD j (q.current N M i j) x := by
    funext x
    by_cases hx : x ∈ q.patch
    · exact currentIdentity hx (d x hx) a n m (r x hx)
    have z (i) : Y N M i =ᶠ[𝓝 x] 0 := by
      filter_upwards [n.2.2 x hx,m.2.2 x hx] with y ny my
      simp [Y,lapsePair,ny,my]
    have v (i j) : q.current N M i j =ᶠ[𝓝 x] 0 := by
      filter_upwards [z i] with y k
      simp [current,k]
    simp [spatial,partialD,fun i => (z i).eq_of_nhds,fun i => (z i).fderiv_eq (𝕜 := ℝ),
      fun i j => (v i j).fderiv_eq (𝕜 := ℝ)]
  rw [e,integral_const_mul,integral_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => (t i j).1]
  simp [k]

theorem weak (op : IsOpen Ω) (balance : b*A = -2*c*Z)
    (law : ∀ z ∈ Ω, f z = f 0 + kinetic A Z z) (s : q.solution Ω f b c 0 U)
    (v : q.Frames) (n : test q.patch N) (m : test q.patch M) :
    q.functionalPair f b c 0 v N M = 0 := by
  obtain ⟨g,φ,d⟩ := s
  have a := fun y hy => (d y hy).2.2.1
  have z := shiftVanishes (fun y hy => (d y hy).2.1) a
    (fun y hy => (d y hy).2.2.2.2) n m
  rw [q.functionalEq,q.canonicalEq,q.pairEq f b c 0 0,q.offShell op balance law a
    (fun y hy => (d y hy).1) _ n m,z,mul_zero]

end Gravity.ClockKinetic.Chart
