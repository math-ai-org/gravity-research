module
public import Gravity.ClockCurvedReading

/-! The displacement law from the smeared Hamiltonian derivative. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockKinetic
open MeasureTheory Filter Topology Set
open scoped ContDiff

namespace Chart
variable (q : Chart)

/-- S contains the second metric and scalar jets in each normal frame.
Z is the derivative with constant lapse, including the algebraic terms. -/
def derivativeAt (f : X → ℝ) (b c e : ℝ) (S : Patch → Jet.Second) (Z N : Patch → ℝ) (x : Patch) :=
  q.density x * Jet.onJet b c e (Jet.velocity f (q.mom x)) (V f (q.mom x))
    (q.grad x) (S x) (Z x) (N x) (q.gradient N x) (fun j i => q.hessian N x i j)

def canonical (f : X → ℝ) (b c e : ℝ) (S : Patch → Jet.Second) (Z N M : Patch → ℝ) :=
  ∫ x, q.derivativeAt f b c e S Z N x * M x - q.derivativeAt f b c e S Z M x * N x

theorem contraction (f : X → ℝ) (b c e : ℝ) (S : Patch → Jet.Second) (Z N : Patch → ℝ) (x : Patch) :
    q.derivativeAt f b c e S Z N x = q.density x * (N x * Z x) + q.responseRate f b c e N x := by
  have h : (∑ i, ∑ j, R f b e i j (q.mom x) * q.hessian N x j i) =
      ∑ i, ∑ j, R f b e i j (q.mom x) * q.hessian N x i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [swapR f b e _ j i]
  simp only [derivativeAt,Jet.onJet,Jet.inFrame,responseRate,Jet.variation,forceFormula,h,mul_add]

theorem canonicalEq (f : X → ℝ) (b c e : ℝ) (S : Patch → Jet.Second) (Z N M : Patch → ℝ) :
    q.canonical f b c e S Z N M = q.pair f b c e N M := by
  apply integral_congr_ae
  filter_upwards with x
  rw [q.contraction,q.contraction]
  ring

theorem originReading {p : Jet.Background} (a : p.Fiber) (f : X → ℝ) (b c e : ℝ)
    {S : Patch → Jet.Second} {Z N : Patch → ℝ}
    (u : (p.w 0).1.2 = q.grad q.origin) (h : (p.w 0).2 = S q.origin)
    (z : Jet.Background.rest b c e (Jet.velocity f q.center) (V f q.center) a = Z q.origin)
    (n : Jet.smooth N) (nc : HasCompactSupport N) :
    let k := Jet.velocity f q.center
    let v := V f q.center
    (∀ η, Jet.smooth η → HasCompactSupport η →
      HasDerivAt (Jet.Background.smeared b c e k v a N η)
        (∫ x, Jet.Background.eulerDensity b c e k v a N x * η x) 0) ∧
    Jet.Background.eulerDensity b c e k v a N 0 =
      Jet.onJet b c e k v (q.grad q.origin) (S q.origin) (Z q.origin)
        (N 0) (Jet.partialGrad N 0) (Jet.partialHess N 0) := by
  rw [← u,← h,← z]
  exact Jet.Background.reading b c e _ _ a n nc

end Chart

theorem fromDensity {Ω : Set X} (op : IsOpen Ω) (con : IsPreconnected Ω) (hz : 0 ∈ Ω)
    {f : X → ℝ} (reg : AnalyticOnNhd ℝ f Ω)
    (even : ∀ᶠ x in 𝓝 (0 : X), f (-x) = f x)
    (nd : Function.Injective (fderiv ℝ (fderiv ℝ f) 0))
    {b c e U : ℝ} (hc : c ≠ 0)
    (weak : ∀ q : Chart, q.solution Ω f b c e U →
      ∃ S Z, ∀ N M,
      test q.patch N → test q.patch M → q.canonical f b c e S Z N M = 0)
    (live : ∃ q : Chart, q.solution Ω f b c e U ∧ V f q.center ≠ 0 ∧ ∃ i, q.slope i ≠ 0) :
    e = 0 ∧ b ≠ 0 ∧ ∃ A Z : ℝ, A ≠ 0 ∧ Z ≠ 0 ∧ b*A = -2*c*Z ∧
      (∀ x ∈ Ω, f x = f 0 + kinetic A Z x) ∧
      (∀ (q : Chart) (g : Chart.Metric) (φ : Patch → ℝ),
        (∀ x ∈ q.patch, q.geometric g φ x) → (∀ x ∈ q.patch, q.mom x ∈ Ω) →
        ∀ S Z' N M, test q.patch N → test q.patch M →
          q.canonical f b c e S Z' N M = b*A * ∫ x, q.spatial φ (Y N M) x) ∧
      (0 < Z → c < 0 → 0 < b*A ∧ (0 < A → 0 < b) ∧ Real.sqrt (b*A)^2 = b*A) := by
  have silent (q : Chart) (s : q.solution Ω f b c e U) :
      ∀ N M, test q.patch N → test q.patch M → q.pair f b c e N M = 0 := by
    obtain ⟨S,Z,h⟩ := weak q s
    intro N M n m
    exact (q.canonicalEq f b c e S Z N M).symm.trans (h N M n m)
  obtain ⟨he,hb,A,Z,ha,hz',balance,law,shift,sign⟩ :=
    displacement op con hz reg even nd hc silent live
  refine ⟨he,hb,A,Z,ha,hz',balance,law,?_,sign⟩
  intro q g φ geom mom S Z' N M n m
  exact (q.canonicalEq f b c e S Z' N M).trans (shift q g φ geom mom N M n m)

end Gravity.ClockKinetic
