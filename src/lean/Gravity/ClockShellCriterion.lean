module
public import Gravity.ClockShellClosure

/-! Weak closure tested on the same constrained densities as in J.3.
No free-data assumption or choice of auxiliary extensions is required. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockKinetic
open MeasureTheory Set Filter Topology
open scoped ContDiff Matrix Matrix.Norms.Operator


def weakClosure (Ω : Set X) (f : X → ℝ) (b c e U : ℝ) :=
  ∀ q : Chart, q.solution Ω f b c e U → ∀ v : q.Frames,
    (∀ x ∈ q.patch, Jet.Background.integrand b c e (v.a x) 0 0 = 0) →
    ∀ N M, test q.patch N → test q.patch M → q.functionalPair f b c e v N M = 0

variable {Ω : Set X} {f : X → ℝ} {b c e U : ℝ}

theorem weakFrames :
    weakClosure Ω f b c e U ↔
      ∀ q : Chart, q.solution Ω f b c e U → ∃ v : q.Frames,
      ∀ N M, test q.patch N → test q.patch M → q.functionalPair f b c e v N M = 0 := by
  constructor
  · intro weak q s
    obtain ⟨_,φ,d⟩ := id s
    obtain ⟨v,h⟩ := q.realizeDensity f b c e φ U
    exact ⟨v,weak q s v (fun x hx => (h x).trans (d x hx).2.2.2.1)⟩
  intro w q s v _ N M n m
  obtain ⟨u,k⟩ := w q s
  exact (q.independent f b c e v u N M).trans (k N M n m)

theorem criterion (op : IsOpen Ω) (con : IsPreconnected Ω) (hz : 0 ∈ Ω)
    (reg : AnalyticOnNhd ℝ f Ω) (even : ∀ᶠ x in 𝓝 (0 : X), f (-x) = f x)
    (nd : Function.Injective (fderiv ℝ (fderiv ℝ f) 0)) (hc : c ≠ 0)
    (live : ∃ q : Chart, q.solution Ω f b c e U ∧ V f q.center ≠ 0 ∧ ∃ i, q.slope i ≠ 0) :
    weakClosure Ω f b c e U ↔
      e = 0 ∧ b ≠ 0 ∧ ∃ A Z : ℝ, A ≠ 0 ∧ Z ≠ 0 ∧ b*A = -2*c*Z ∧
        ∀ x ∈ Ω, f x = f 0 + kinetic A Z x := by
  constructor
  · intro w
    obtain ⟨a,d,A,Z,p,q,t,k,_⟩ := clockLaw op con hz reg even nd hc (weakFrames.mp w) live
    exact ⟨a,d,A,Z,p,q,t,k⟩
  rintro ⟨rfl,_,A,Z,_,_,t,k⟩ q sol v _ _ _ n m
  exact Chart.weak op t k sol v n m

end Gravity.ClockKinetic
