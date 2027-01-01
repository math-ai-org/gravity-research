module
public import Gravity.ClockCotangent

/-! Pair the configuration gradients with the momentum derivatives.
The zeroth-order pairing Z can depend on the data but not on the lapses. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockKinetic
open MeasureTheory Filter Topology Set
open scoped ContDiff

namespace Chart
variable (q : Chart)

def poisson (f : X → ℝ) (b c e : ℝ) (Z N M : Patch → ℝ) :=
  ∫ x, q.cotangent f b c e Z N x * M x - q.cotangent f b c e Z M x * N x

theorem coeffContinuous {g : Metric} {φ : Patch → ℝ} {x : Patch}
    (a : q.analytic g φ x) {f : X → ℝ} (reg : AnalyticAt ℝ f (q.mom x)) (b c e : ℝ) :
    (∀ i j, ContinuousAt (q.flux f b e i j) x) ∧ (∀ i, ContinuousAt (q.drift f b c e i) x) := by
  obtain ⟨_,p,d,_,r,h,u⟩ := a
  have dp := reg.fderiv.continuousAt.comp p.continuousAt
  have dc := d.continuousAt
  have dr := fun i j => (r i j).continuousAt
  have dh := fun i j k => (h i j k).continuousAt
  have du := fun i => (u i).continuousAt
  have t (i j : I) := (regularR reg.contDiffAt b e i j).continuousAt.comp p.continuousAt
  have fl (i j : I) : ContinuousAt (q.flux f b e i j) x := by
    unfold flux
    fun_prop
  refine ⟨fl,fun i => ?_⟩
  unfold drift trK K V
  fun_prop

def silent (f : X → ℝ) (b c e : ℝ) :=
  ∃ Z, ∀ N M, test q.patch N → test q.patch M → q.poisson f b c e Z N M = 0

theorem close {Ω : Set X} {f : X → ℝ} (reg : AnalyticOnNhd ℝ f Ω) {b c e U : ℝ}
    (sol : q.solution Ω f b c e U) (w : q.silent f b c e) : q.closed f b c e := by
  obtain ⟨g,φ,h⟩ := sol
  obtain ⟨Z,hz⟩ := w
  have smooth (x : Patch) (hx : x ∈ q.patch) :=
    q.coeffContinuous (h x hx).2.1 (reg _ (h x hx).1) b c e
  intro N M n m
  rw [← rateIntegral Z n m (q.symFlux f b e) (fun x hx => (smooth x hx).1)
    (fun x hx => (smooth x hx).2)]
  simpa only [poisson, lower] using hz N M n m

end Chart

theorem fromCanonical {Ω : Set X} (op : IsOpen Ω) (con : IsPreconnected Ω) (hz : 0 ∈ Ω)
    {f : X → ℝ} (reg : AnalyticOnNhd ℝ f Ω)
    (even : ∀ᶠ x in 𝓝 (0 : X), f (-x) = f x)
    (nd : Function.Injective (fderiv ℝ (fderiv ℝ f) 0))
    {b c e U : ℝ} (hc : c ≠ 0)
    (closed : ∀ q : Chart, q.solution Ω f b c e U → q.silent f b c e)
    (live : ∃ q : Chart, q.solution Ω f b c e U ∧ V f q.center ≠ 0 ∧ ∃ i, q.slope i ≠ 0) :
    e = 0 ∧ b ≠ 0 ∧ ∃ A Z : ℝ, A ≠ 0 ∧ Z ≠ 0 ∧ b*A = -2*c*Z ∧
      (∀ x ∈ Ω, f x = f 0 + kinetic A Z x) ∧
      ∀ x ∈ Ω, ∀ (T : I → X) (u : I → ℝ) i, response f b c e x T u i =
        b*A*(2*divP T i - x 6*u i) :=
  fromConstraints op con hz reg even nd hc (fun q h => q.close reg h (closed q h)) live

end Gravity.ClockKinetic
