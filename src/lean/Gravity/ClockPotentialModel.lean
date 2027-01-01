module
public import Gravity.ClockPotentialProlongation

/-! Connect the coordinate potential to the actual spatial variation
of each field, allowing additional higher jets in the kinetic law. -/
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

theorem represents (s : ContDiff ℝ ∞ (π ∘ q.b))
    (p : ∀ x, (metric (π (q.b x)).1).PosDef) (j : prolongs π q.J) :
    (C.symbol s p).represents q.J (C.energy ∘ π) q.b := by
  intro a x
  let y := π (q.b x)
  have d := (C.smoothEnergy (p := y) (p x)).differentiableAt (by simp)
  refine ⟨fderiv ℝ C.energy y (axis a,0),fun η h => ?_⟩
  have u : ContDiff ℝ ∞ (alongAxis a η) := by
    unfold alongAxis
    exact h.smul contDiff_const
  have e : π (q.J.op (alongAxis a η) x) = Coefficients.change (axis a) η x :=
    (j _ u x).trans (axisVariation a h x)
  rw [(d.hasFDerivAt.comp (f := (π : B → Site)) (q.b x) π.hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply,e]
  exact C.differential d (axis a) η x

structure Model (π : B →L[ℝ] Site) (C : Coefficients) (H : B → X → ℝ) (q : SectionData B) : Prop where
  positive : ∀ x, (metric (π (q.b x)).1).PosDef
  derivative : prolongs π q.J
  rest : ∀ x, ∀ᶠ y in 𝓝 (q.b x), Regular H y ∧ H y 0 = -C.energy (π y)
  configuration : q.reads H

namespace Model
variable (m : Model π C H q)

include m in
theorem differential (x : Patch) : DifferentiableAt ℝ (C.energy ∘ π) (q.b x) :=
  ((C.smoothEnergy (p := π (q.b x)) (m.positive x)).differentiableAt (by simp)).comp
    (q.b x) π.differentiableAt

variable [FiniteDimensional ℝ B]

include m in
theorem tensorLaw {x : Patch} (hx : x ∈ q.O) (w : X) (T : Matrix3) (s : sym T) :
    inertia H (q.b x) w (Geometry.encode T 0) =
      ∑ a, (∑ i, ∑ j, C.second (π (q.b x)) (axis a) i j * T i j) * w a :=
  q.readTensor m.configuration m.rest m.differential
    (represents (π.contDiff.comp q.smooth) m.positive m.derivative) hx w T s

include m in
theorem scalarLaw {x : Patch} (hx : x ∈ q.O) (w : X) (k : I)
    (s : sym (q.g.Γ x k)) :
    inertia H (q.b x) w (axis 6) * q.g.u x k =
      ∑ a, ((∑ i, ∑ j, C.second (π (q.b x)) (axis a) i j * q.g.Γ x k i j) +
        (2 * (∑ j, partialD j (fun y => C.second (π (q.b y)) (axis a) k j) x) -
          C.first (π (q.b x)) (axis a) k)) * w a :=
  q.readScalar m.configuration m.rest m.differential
    (represents (π.contDiff.comp q.smooth) m.positive m.derivative) hx w k s

end Model
end Potential
end Gravity.ClockRecursion
