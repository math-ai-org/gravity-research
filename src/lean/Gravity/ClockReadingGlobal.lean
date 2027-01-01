module
public import Gravity.ClockReadingGerm

/-! The displacement identity for arbitrary compactly supported lapses
on the chart, even if their supports cross several momentum patches. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion.Reading
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff
open Jet (smooth)

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {H : B → X → ℝ} {J : Prolongation B} {O U V : Set Patch}
  {N M L : Patch → ℝ} {P : Patch → X} {x : Patch}

namespace Chart

variable {c : Chart B} (d : c.Reads J H O) (h : ∀ y ∈ O, P y ∈ c.fiber y)
    (p : ContDiff ℝ ∞ P) (j : LocalJet J)

include d h p j

theorem displacement (n : test O N) (m : test O M) :
    normal J H (c.b 0) P N M = shiftValue P ((c.g 0).shift N M) := by
  have s (y) (hy : y ∈ O) : ContDiffAt ℝ ∞ (Function.uncurry H) (c.b 0 y,P y) :=
    d.smooth.contDiffAt (c.opened.mem_nhds (h y hy))
  have plus (A B) (a : test O A) (b : test O B) :=
    normalAdd (J := J) (c.smooth 0) p s a b m
  have zero : test O 0 := ⟨contDiff_const,HasCompactSupport.zero,
    fun _ _ => Eventually.of_forall fun _ => rfl⟩
  apply coverTests (fun A => normal J H (c.b 0) P A M = shiftValue P ((c.g 0).shift A M))
    _ _ _ n
  · have a := plus _ _ zero zero
    have b := shiftAdd (c.g 0) p zero zero m
    rw [zero_add] at a b
    linarith
  · intro A B a b e f
    rw [plus A B a b,shiftAdd (c.g 0) p a b m,e,f]
  intro y hy
  obtain ⟨V,o,i,u,k⟩ := bracketClosure d hy p (h y hy)
  refine ⟨V,o,i,u,fun A a => ?_⟩
  obtain ⟨χ,r,l,w,z⟩ := SpinSymbol.cutoff a.2.1 o (supportInside a)
  have b : test V (χ*M) := by
    refine ⟨r.mul m.1,l.mul_right,fun t ht => ?_⟩
    filter_upwards [z t ht] with q hq
    simp [hq]
  have e (t) : M =ᶠ[𝓝 t] χ*M ∨ A =ᶠ[𝓝 t] 0 := by
    by_cases t' : t ∈ tsupport A
    · left
      filter_upwards [w t t'] with q hq
      simp [hq]
    exact .inr (notMem_tsupport_iff_eventuallyEq.mp t')
  have eq := k.self_of_nhds A (χ*M) a b
  rw [show (c.g 0).shift A M = (c.g 0).shift A (χ*M) from
    funext fun t => shiftCongr _ (e t),← eq]
  apply integral_congr_ae
  filter_upwards with t
  rw [exchangeCongr j (cutoff (c.smooth 0) p s (restrict u a))
    (cutoff (c.smooth 0) p s m) (cutoff (c.smooth 0) p s (restrict u b)) (e t)]

omit d h p j in
theorem secondOrder {F : Potential.Site → X → ℝ} {q : Chart Potential.Site}
    {p' : Patch → X} (k : q.Reads Potential.prolong F O)
    (v : ∀ y ∈ O, p' y ∈ q.fiber y) (a : ContDiff ℝ ∞ p')
    (n : test O N) (m : test O M) :
    normal Potential.prolong F (q.b 0) p' N M = shiftValue p' ((q.g 0).shift N M) :=
  displacement k v a localProlong n m

end Chart
end Gravity.ClockRecursion.Reading
