module
public import Gravity.ClockReadingLocalize

/-! The energy constraint follows from preservation of the readings
and the weight-one transformation of H under spatial dilations. -/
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
open Potential (Site metric)
variable {π : B →L[ℝ] Site}
variable {z : State B} {g : Curve B}

def preserved (π : B →L[ℝ] Site) (J : Prolongation B) (H : B → X → ℝ)
    (O : Set Patch) (z : State B) :=
  ∀ N, test O N → ∃ f, generates π J O z (fun w => w.energy H N) f ∧
    ∀ᶠ t in 𝓝 0, (f t).readings J H O

/-- Only the action of spatial covariance at the center of a compactly
supported dilation is required. Its Jacobian there is exp(3t). -/
def spatialAction (π : B →L[ℝ] Site) (J : Prolongation B) (H : B → X → ℝ) (O : Set Patch) (z : State B) :=
  ∀ x ∈ O, ∀ Z : Patch → Patch, ContDiff ℝ ∞ Z → HasCompactSupport Z →
    (∀ y ∉ O, Z y = 0) → (∀ᶠ y in 𝓝 x, Z y = y-x) →
    ∃ g, generates π J O z (fun w => w.spatial π Z) g ∧
      ∀ᶠ t in 𝓝 0, (g t).density H x = Real.exp (3*t) * z.density H x

theorem dilation (o : IsOpen O) (hx : x ∈ O) :
    ∃ Z : Patch → Patch, ContDiff ℝ ∞ Z ∧ HasCompactSupport Z ∧
      (∀ y ∉ O, Z y = 0) ∧ (∀ᶠ y in 𝓝 x, Z y = y-x) := by
  obtain ⟨b,h,c,e,l⟩ := SpinSymbol.cutoff (K := {x}) isCompact_singleton o
    (singleton_subset_iff.mpr hx)
  refine ⟨b • (fun y => y - x),h.smul (contDiff_id.sub contDiff_const),c.smul_right,?_,?_⟩
  · intro y hy
    simp [Pi.smul_apply',(l y hy).self_of_nhds]
  filter_upwards [e x rfl] with y hy
  simp [Pi.smul_apply',hy]

theorem constraints (a : z.readings J H O) (m : preserved π J H O z)
    (s : spatialAction π J H O z) (hx : x ∈ O) :
    z.density H x = 0 ∧ z.momentumDensity π x = 0 := by
  refine ⟨?_,State.constraint a hx⟩
  obtain ⟨Z,k,c,v,e⟩ := dilation a.1.openSet hx
  obtain ⟨g,b,d⟩ := s x hx Z k c v e
  have h : change (pathEnergy H g) x = 0 := by
    refine coordinateTest a.1.openSet hx (fun _ hy => energyRegular a b.1.1 hy) ?_
    intro N n
    obtain ⟨f,u,r⟩ := m N n
    apply reciprocity u b
    filter_upwards [r] with t ht
    exact State.spatialZero ht v
  have t := pathDerivative (energyRegular a b.1.1 hx)
  rw [h] at t
  have p := (((hasDerivAt_id' (0:ℝ)).const_mul 3).exp.mul_const (z.density H x))
  have w := t.unique (p.congr_of_eventuallyEq d)
  simp at w
  exact w

end Reading
end Gravity.ClockRecursion
