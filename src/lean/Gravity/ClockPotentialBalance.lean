module
public import Gravity.ClockPotentialTraceRate
public import Gravity.ClockPotentialTraceFirst
public import Gravity.ClockPotentialSymbolSum

/-! The trace reading separates into a scalar-gradient term and an
expression depending only on the metric jet and the scalar value. -/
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

def Coefficients.remainder (C : Coefficients) (u : X) (G : Triple) (E : Jet.Quad) (k : I) :=
  -4 * volumeAt u * C.b (u 6) *
      (∑ i, ∑ j, upper u i j * Jet.christ (upper u) G k i j) +
    2 * C.b (u 6) * (∑ j, metricRate u G k j) +
    volumeAt u * deriv (C.curvaturePart u G E k) 0

def balance (C : Coefficients) (p : Site) (k : I) :=
  volumeAt p.1 * (4*C.e (p.1 6) + 8*deriv C.b (p.1 6)) * raisedGrad p k =
    C.remainder p.1 p.2.1.1 p.2.2.1 k

variable [FiniteDimensional ℝ B] {x : Patch}
namespace Model
variable (m : Model π C H q)

include m in
theorem traceBalance (hx : x ∈ q.O) (a : At (π ∘ q.b) q.g x) (k : I) :
    balance C (π (q.b x)) k := by
  let p := π (q.b x)
  have s (j : I) := a.traceRate C k j
  simp only [Function.comp_apply] at s
  have t : (∑ i, ∑ j, C.second p (traceAxis p.1) i j * q.g.Γ x k i j) =
      -4 * volumeAt p.1 * C.b (p.1 6) * (∑ i, ∑ j, upper p.1 i j *
        Jet.christ (upper p.1) p.2.1.1 k i j) := by
    rw [a.connection]
    simp only [p,C.traceSecond (m.positive x),Function.comp_apply,Finset.mul_sum,mul_assoc]
  have d : (∑ j, partialD j (fun y => C.second (π (q.b y)) (traceAxis p.1) k j) x) =
      C.b (p.1 6) * (∑ j, metricRate p.1 p.2.1.1 k j) -
        4 * volumeAt p.1 * deriv C.b (p.1 6) * raisedGrad p k := by
    simp only [p,s,Finset.sum_sub_distrib,← Finset.mul_sum,raisedGrad]
  have h := m.response hx a (traceAxis p.1) k
  rw [m.traceMixed hx,a.slope,t,d,C.traceFirst (m.positive x)] at h
  simp only [Function.comp_apply] at h
  unfold balance Coefficients.remainder
  dsimp only [p] at h
  linear_combination h

end Model
end Potential
end Gravity.ClockRecursion
