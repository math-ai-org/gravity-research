module
public import Gravity.ClockPotentialTrace

/-! Differentiate the principal symbol at a fixed trace velocity.
Separate the metric derivative from the gradient of b. -/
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
variable {p p' : Site} {u : X} {k : I}

open scoped Matrix.Norms.Operator
variable {f : Patch → Site} {g : Geometry} {x : Patch}

def weight (K : Matrix3) (k j : I) (A : Matrix3) :=
  2 * (raised A K k j - tr A K * A k j)

def mass (K : Matrix3) (k j : I) (M : Mat) :=
  root M * weight K k j (fun a b => M⁻¹ a b)

theorem massDiff (K : Matrix3) (k j : I) {M : Mat} (a : M.PosDef) :
    DifferentiableAt ℝ (mass K k j) M := by
  have r : ContDiffAt ℝ ∞ root M := ClockLocal.det.contDiffAt.sqrt a.det_pos.ne'
  have s : ContDiff ℝ ∞ (weight K k j) := by unfold weight tr raised; fun_prop
  have h := GraphRank.smoothInv a.isUnit
  have e : ContDiffAt ℝ ∞ (fun A : Mat => fun i l => A⁻¹ i l) M :=
    contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun l =>
      (GraphLog.entry i l).contDiff.contDiffAt.comp M h
  exact (r.mul (s.contDiffAt.comp M e)).differentiableAt (by simp)

def metricRate (u : X) (G : Triple) (k j : I) :=
  fderiv ℝ (mass (covariant u) k j) (metric u)
    (Matrix.of fun a b => 2 * G j a b)

namespace At
variable (a : At f g x)
include a

theorem traceRate (C : Coefficients) (k j : I) :
    partialD j (fun y => C.second (f y) (traceAxis (f x).1) k j) x =
      C.b ((f x).1 6) * metricRate (f x).1 (f x).2.1.1 k j -
        4 * volumeAt (f x).1 * deriv C.b ((f x).1 6) * (upper (f x).1 k j * (f x).2.1.2 j) := by
  let L := mass (covariant (f x).1) k j
  have eq (y : Patch) : C.second (f y) (traceAxis (f x).1) k j =
      C.b ((f y).1 6) * L (spatial f y) := by
    rw [Coefficients.second,Coefficients.principalAt,principal,traceTensor,traceScalar]
    change _ = _ * (volumeAt (f y).1 * weight (covariant (f x).1) k j (upper (f y).1))
    unfold weight
    ring
  have val : L (spatial f x) = -4 * volumeAt (f x).1 * upper (f x).1 k j := by
    change volumeAt (f x).1 * weight (covariant (f x).1) k j (upper (f x).1) = _
    rw [weight,raiseMetric a.pos,traceMetric a.pos]
    ring
  have h : DifferentiableAt ℝ L (spatial f x) := massDiff _ _ _ a.pos
  have t := h.hasFDerivAt.comp x (a.smoothSpatial.differentiable (by simp) x).hasFDerivAt
  have d : partialD j (fun y => L (spatial f y)) x =
      metricRate (f x).1 (f x).2.1.1 k j := by
    have u : fderiv ℝ (spatial f) x (dir j) = Matrix.of fun i l => 2 * (f x).2.1.1 j i l :=
      Matrix.ext fun i l => a.metricD j i l
    change fderiv ℝ (L ∘ spatial f) x (dir j) = _
    rw [t.fderiv]
    exact congrArg (fderiv ℝ L (spatial f x)) u
  have b : DifferentiableAt ℝ (fun y => C.b ((f y).1 6)) x :=
    (C.curvature.differentiable (by simp) _).comp x a.scalarDiff
  simp_rw [eq]
  rw [productAt b (M := fun y => L (spatial f y)) t.differentiableAt,d,val,a.chain _ C.curvature]
  ring

end At
end Potential
end Gravity.ClockRecursion
