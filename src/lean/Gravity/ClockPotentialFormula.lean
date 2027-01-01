module
public import Gravity.ClockPotentialCoupling

/-! The scalar derivative is computed along a realizable variation of
the value at fixed metric and fixed spatial jet. -/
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

namespace Coefficients
variable (C : Coefficients)

def closed (p : Site) (w : X) :=
  let φ := p.1 6
  let A := upper p.1
  let K := tensor w
  volumeAt p.1 * (-Jet.potential (C.b φ) (C.c φ) (-2 * deriv C.b φ) A p.2 +
    C.b φ * (normSq A K - tr A K ^ 2) - 2 * deriv C.b φ * tr A K * w 6 -
    (C.c φ + 2 * deriv (deriv C.b) φ) * (w 6)^2 - C.U φ)

end Coefficients

variable [FiniteDimensional ℝ B] {Ω : Set B}
namespace chartRange
variable (r : chartRange π C H Ω) (op : IsOpen Ω) {z : B}
include r op

theorem derivative (hz : z ∈ Ω) :
    deriv C.e ((π z).1 6) = -2 * deriv (deriv C.b) ((π z).1 6) := by
  obtain ⟨v,e⟩ := r.vary hz 1 0
  let t := (π z).1 6
  let F := fun a : ℝ => z + (a - t) • v
  have h : Tendsto F (𝓝 t) (𝓝 z) := by
    have s : Continuous F := by unfold F; fun_prop
    simpa [F] using s.tendsto t
  have eq : C.e =ᶠ[𝓝 t] fun a => -2 * deriv C.b a := by
    filter_upwards [h.eventually (op.eventually_mem hz)] with a ha
    have u : (π (F a)).1 6 = a := by
      simp [F,t,e,axis]
    simpa only [u] using r.coupling op ha
  have d : DifferentiableAt ℝ (deriv C.b) t :=
    (C.curvature.of_le (m := 2) (by simp)).differentiable_deriv_two _
  exact eq.deriv_eq.trans (d.hasDerivAt.const_mul (-2)).deriv

theorem formula (hz : z ∈ Ω) :
    lagrangian (H z) =ᶠ[𝓝 0] C.closed (π z) := by
  filter_upwards [r.localFormula op hz] with w hw
  rw [hw,Coefficients.energy,Coefficients.kinetic,Coefficients.closed]
  simp only [r.derivative op hz,r.coupling op hz]
  ring

end chartRange
end Potential
end Gravity.ClockRecursion
