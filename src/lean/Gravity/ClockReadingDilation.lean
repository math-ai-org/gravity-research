module
public import Gravity.ClockReadingBracket

/-! Compare the response under q ↦ (1+t)q with the response for
the spatial vector held fixed. Its lowered covector changes by 1+t.
The difference measures the spatial generator itself. -/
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

def momentumReading (c : Chart B) (J : Prolongation B) (H : B → X → ℝ)
    (P : Patch → X) (O : Set Patch) :=
  ∀ N M, test O N → test O M → ∃ a,
    HasDerivAt (fun t => normal J H (c.b t) P N M) a 0 ∧
    HasDerivAt (fun t => shiftValue P (fixed (c.g t) t N M)) a 0

theorem responseZero {F G : ℝ → ℝ} {a : ℝ} (f : HasDerivAt F a 0)
    (g : HasDerivAt G a 0) (e : ∀ᶠ t in 𝓝 0, G t = (1+t)*F t) : F 0 = 0 := by
  have q := (((hasDerivAt_id' (0 : ℝ)).const_add 1).fun_mul f).congr_of_eventuallyEq e
  have l := g.unique q
  linarith

include d hx in
theorem shiftZero (p : ContDiff ℝ ∞ P) (h : P x ∈ c.fiber x)
    (m : c.momentumReading J H P O) :
    ∃ V, IsOpen V ∧ x ∈ V ∧
      ∀ N M, test V N → test V M → shiftValue P ((c.g 0).shift N M) = 0 := by
  obtain ⟨V,v,i,a,e⟩ := bracketClosure d hx p h
  refine ⟨V,v,i,?_⟩
  intro N M n l
  obtain ⟨r,f,g⟩ := m N M (restrict a n) (restrict a l)
  rw [← e.self_of_nhds N M n l]
  apply responseZero f g
  filter_upwards [e] with t ht
  rw [fixedValue _ _ n l,ht N M n l]

end Chart

end Reading
end Gravity.ClockRecursion
