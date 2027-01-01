module
public import Gravity.ClockReadingSegment

/-! Propagate equality of the defect through the connected momentum
fiber, on a common smaller patch and for nearby metric parameters. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff
open Jet (smooth adjoint partialGrad partialHess evaluate Triple Second)

namespace Reading
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {H : B → X → ℝ} {J : Prolongation B} {O : Set Patch}
  {N M : Patch → ℝ} {P Q R : Patch → X} {x : Patch}

namespace Chart
variable {c : Chart B} (d : c.Reads J H O) (hx : x ∈ O)

include d hx

theorem constants {v w : X} (a : v ∈ c.fiber x) (b : w ∈ c.fiber x) :
    c.agree J H x (fun _ => v) (fun _ => w) := by
  refine (d.connected x hx).induction₂
    (fun i j => c.agree J H x (fun _ => i) (fun _ => j)) ?_
    (fun _ _ _ _ _ _ => c.join) (fun _ _ _ _ => c.reverse) a b
  intro i hi
  obtain ⟨K,m,e⟩ := segment d hx hi
  filter_upwards [mem_nhdsWithin_of_mem_nhds m] with j hj
  exact e _ _ contDiff_const contDiff_const (mem_of_mem_nhds m) hj

theorem closes (p : ContDiff ℝ ∞ P) (h : P x ∈ c.fiber x) :
    ∃ U ∈ 𝓝 x, ∀ᶠ t in 𝓝 0, ∀ N M, test U N → test U M → c.defect J H t N M P = 0 := by
  obtain ⟨K,m,e⟩ := segment d hx h
  have a := e P (fun _ => P x) p contDiff_const (mem_of_mem_nhds m) (mem_of_mem_nhds m)
  obtain ⟨U,u,v⟩ := c.join a (constants d hx h (d.zero x hx))
  refine ⟨U,u,?_⟩
  filter_upwards [v,d.rest] with t ht r
  intro N M n l
  rw [ht N M n l]
  exact J.restDefect H _ _ _ _ r

end Chart

end Reading
end Gravity.ClockRecursion
