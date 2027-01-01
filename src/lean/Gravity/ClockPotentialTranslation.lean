module
public import Gravity.ClockNormalClassification

/-! Scalar translations need only identify germs of H at zero
momentum. Equality of the quadratic terms follows by differentiating
the same locally selected inverse branch. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff
open Jet (smooth adjoint partialGrad partialHess evaluate Triple Second)

namespace Potential
open Jet (Spatial firstJet secondJet hessianJet gradientJet)
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {π : B →L[ℝ] Site} {C : Coefficients} {H : B → X → ℝ} {q : SectionData B}
variable {Ω : Set B} {z y : B}

theorem legendreCongr (a : Regular H z) (e : H y =ᶠ[𝓝 0] H z) :
    lagrangian (H y) =ᶠ[𝓝 0] lagrangian (H z) := by
  obtain ⟨d,o,r,l⟩ := localBranch a.analytic a.even a.hessian
  have t : Tendsto (inverse (H z)) (𝓝 0) (𝓝 0) := by simpa only [o] using d.continuousAt.tendsto
  have v : momentum (H y) =ᶠ[𝓝 0] momentum (H z) := by
    filter_upwards [e.fderiv (𝕜 := ℝ)] with p hp
    unfold momentum
    rw [hp]
  have i : inverse (H y) =ᶠ[𝓝 0] inverse (H z) := by
    apply branchLocal d.continuousAt o
    · filter_upwards [v,l] with p hp a
      rw [hp,a]
    filter_upwards [t.eventually v,r] with u hu b
    rw [hu,b]
  filter_upwards [i,t.eventually e] with u a b
  simp only [lagrangian,a,b]

theorem shiftMetric (u : X) (s : ℝ) :
    metric (u+s • axis 6) = metric u := by
  ext i j
  change 2 * (u + s • axis 6) (slot i j) = 2 * u (slot i j)
  have t : axis 6 (slot i j) = 0 := congrFun (congrFun pureScalar i) j
  simp [t]

def scalarSymmetry (π : B →L[ℝ] Site) (H : B → X → ℝ) (Ω : Set B) :=
  ∀ z ∈ Ω, ∀ s : ℝ, ∃ y ∈ Ω, (π y).1 = (π z).1 + s • axis 6 ∧
    (π y).2 = (π z).2 ∧ H y =ᶠ[𝓝 0] H z

variable [FiniteDimensional ℝ B]
namespace chartRange
variable (r : chartRange π C H Ω) (op : IsOpen Ω)
include r op

theorem kineticCongr (hz : z ∈ Ω) (hy : y ∈ Ω) (e : H y =ᶠ[𝓝 0] H z) (v : X) :
    C.kinetic (π y).1 v = C.kinetic (π z).1 v := by
  have k : inertia H y = inertia H z :=
    ((legendreCongr (r.regular hz) e).fderiv (𝕜 := ℝ)).fderiv_eq
  rw [← r.secondOrder op hz,← r.secondOrder op hy,quadraticForm (r.regular hz),
    quadraticForm (r.regular hy),k]

end chartRange
end Potential
end Gravity.ClockRecursion
