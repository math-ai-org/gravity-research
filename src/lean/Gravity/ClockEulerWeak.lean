module
public import Gravity.ClockEulerLocalize

/-! Localize the second Hamilton equation. R pairs the time rate
of the momentum density, minus its shift Lie derivative, with the
fixed coordinate direction w. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion.Space
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff Matrix Matrix.Norms.Operator
open Potential
open Jet (smooth Triple Quad)
open Gravity.ClockRecursion.Potential.Normal (Γ ricci compatible gammaSym)
variable {f d : Patch → Site} {x : Patch} {p : Site}
variable (a : Honest f) (b : Honest d) (h : (metric (f x).1).PosDef)
variable {N : Patch → ℝ} (n : smooth N)
variable {η : Patch → ℝ} {O : Set Patch} (k : test O η) (w : X)
variable {B U : ℝ} {P : Patch → X}

def weak (B U : ℝ) (f : Patch → Site) (P : Patch → X) (N : Patch → ℝ)
    (O : Set Patch) (R : Patch → X → ℝ) :=
  ∀ w η, test O η →
    (∫ y, η y * R y w + variation B U f (probe η w) P N y) = 0

include a n
theorem pointwise (pos : ∀ y ∈ O, (metric (f y).1).PosDef) (o : IsOpen O)
    (r : regular B U f P N O) {R : Patch → X → ℝ}
    (rate : ∀ w, ∀ y ∈ O, ContinuousAt (fun z => R z w) y)
    (eq : weak B U f P N O R) (hx : x ∈ O) :
    R x w + reaction B U (f x) (P x) N x w = 0 := by
  let F := fun y => R y w + reaction B U (f y) (P y) N y w
  have c (y) (hy : y ∈ O) : ContinuousAt F y :=
    (rate w y hy).add (reactionContinuous a n w pos o hy r)
  refine localZero o c ?_ hx
  intro η k
  obtain ⟨⟨g,u⟩,l,v⟩ := discard a n k w pos
  have i : Integrable (fun y => η y * F y) :=
    (localProduct c k).integrable_of_hasCompactSupport k.2.1.mul_right
  have e := eq w η k
  have t (y : Patch) :
      η y * R y w + variation B U f (probe η w) P N y =
      (η y * F y - B * div (surface f (probe η w) N) y) + div (flow f (probe η w) N) y := by
    rw [variationValue a n k w B U pos P]
    unfold F
    ring
  simp only [t] at e
  have ii : Integrable (fun y => η y * F y - B * div (surface f (probe η w) N) y) :=
    i.sub (g.const_mul B)
  rw [integral_add ii l,integral_sub i (g.const_mul B),
    integral_const_mul,u,v,mul_zero,sub_zero,add_zero] at e
  exact e

end Gravity.ClockRecursion.Space
