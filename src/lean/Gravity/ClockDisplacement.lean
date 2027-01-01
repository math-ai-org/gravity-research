module
public import Gravity.ClockGreen

/-! The weak displacement theorem for the separated Hamiltonian.
The bracket uses the normal-coordinate density variation. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockKinetic
open MeasureTheory Filter Topology Set
open scoped ContDiff

namespace Chart
variable (q : Chart)

def responseRate (f : X → ℝ) (b c e : ℝ) (N : Patch → ℝ) (x : Patch) :=
  q.density x * deriv (Jet.density b c e (Jet.velocity f (q.mom x)) (V f (q.mom x))
    (q.grad x) (-q.gradient N x) (q.hessian N x)) 0

def pair (f : X → ℝ) (b c e : ℝ) (N M : Patch → ℝ) :=
  ∫ x, q.responseRate f b c e N x * M x - q.responseRate f b c e M x * N x

theorem pairEq (f : X → ℝ) (b c e : ℝ) (Z N M : Patch → ℝ) :
    q.pair f b c e N M = q.poisson f b c e Z N M := by
  apply integral_congr_ae
  filter_upwards with x
  simp only [cotangent,responseRate,Jet.variation]
  ring

end Chart

/-- Only weak closure on solutions enters. In the conclusion neither the
geometric constraints nor analyticity of the test fields is required. -/
theorem displacement {Ω : Set X} (op : IsOpen Ω) (con : IsPreconnected Ω) (hz : 0 ∈ Ω)
    {f : X → ℝ} (reg : AnalyticOnNhd ℝ f Ω)
    (even : ∀ᶠ x in 𝓝 (0 : X), f (-x) = f x)
    (nd : Function.Injective (fderiv ℝ (fderiv ℝ f) 0))
    {b c e U : ℝ} (hc : c ≠ 0)
    (weak : ∀ q : Chart, q.solution Ω f b c e U → ∀ N M,
      test q.patch N → test q.patch M → q.pair f b c e N M = 0)
    (live : ∃ q : Chart, q.solution Ω f b c e U ∧ V f q.center ≠ 0 ∧ ∃ i, q.slope i ≠ 0) :
    e = 0 ∧ b ≠ 0 ∧ ∃ A Z : ℝ, A ≠ 0 ∧ Z ≠ 0 ∧ b*A = -2*c*Z ∧
      (∀ x ∈ Ω, f x = f 0 + kinetic A Z x) ∧
      (∀ (q : Chart) (g : Chart.Metric) (φ : Patch → ℝ),
        (∀ x ∈ q.patch, q.geometric g φ x) → (∀ x ∈ q.patch, q.mom x ∈ Ω) →
        ∀ N M, test q.patch N → test q.patch M →
          q.pair f b c e N M = b*A * ∫ x, q.spatial φ (Y N M) x) ∧
      (0 < Z → c < 0 → 0 < b*A ∧ (0 < A → 0 < b) ∧ Real.sqrt (b*A)^2 = b*A) := by
  have h (q : Chart) (s : q.solution Ω f b c e U) : q.silent f b c e :=
    ⟨0, fun N M n m => (q.pairEq f b c e 0 N M).symm.trans (weak q s N M n m)⟩
  obtain ⟨he,hb,A,Z,ha,hz',balance,law,_⟩ := fromCanonical op con hz reg even nd hc h live
  subst e
  refine ⟨rfl,hb,A,Z,ha,hz',balance,law,?_,?_⟩
  · intro q g φ geom mom N M n m
    exact (q.pairEq _ _ _ _ 0 _ _).trans (q.offShell op balance law geom mom 0 n m)
  intro p neg
  have pos : 0 < b*A := balance.symm ▸ mul_pos (by linarith : 0 < -2*c) p
  exact ⟨pos,fun a => pos_of_mul_pos_left pos a.le,Real.sq_sqrt pos.le⟩

end Gravity.ClockKinetic
