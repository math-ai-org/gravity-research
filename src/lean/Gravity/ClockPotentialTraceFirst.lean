module
public import Gravity.ClockPotentialConformal

/-! Along a trace variation of the metric gradient the only dependence
of the first symbol on dφ comes from the perturbed connection. -/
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
namespace Coefficients
variable (C : Coefficients)

def shifted (p : Site) (k : I) (t : ℝ) : Spatial :=
  p.2 + t • ((conformal p.1 k,0),0)

def curvaturePart (u : X) (G : Triple) (E : Jet.Quad) (k : I) (t : ℝ) :=
  Jet.potential (C.b (u 6)) 0 0 (upper u) ((G + t • conformal u k,0),E,0)

theorem shiftedValue (a : (metric p.1).PosDef) (k : I) (t : ℝ) :
    Jet.potential (C.b (p.1 6)) (C.c (p.1 6)) (C.e (p.1 6)) (upper p.1) (shifted p k t) =
      C.curvaturePart p.1 p.2.1.1 p.2.2.1 k t +
      Jet.potential 0 (C.c (p.1 6)) (C.e (p.1 6)) (upper p.1) p.2 -
      t * (C.e (p.1 6) * raisedGrad p k) := by
  rw [raisedGrad,← neg_neg (∑ j, upper p.1 k j * p.2.1.2 j),← weightedGamma a k p.2.1.2]
  simp only [shifted,curvaturePart,Jet.potential,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
    Prod.smul_snd,smul_zero,add_zero,Jet.christAdd,add_mul,mul_assoc,
    Finset.sum_add_distrib,← Finset.mul_sum]
  rw [mul_neg,mul_neg,sub_neg_eq_add,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem traceFirst (a : (metric p.1).PosDef) (k : I) :
    C.first p (traceAxis p.1) k = -volumeAt p.1 *
      (deriv (C.curvaturePart p.1 p.2.1.1 p.2.2.1 k) 0 - C.e (p.1 6) * raisedGrad p k) := by
  have s : DifferentiableAt ℝ (C.curvaturePart p.1 p.2.1.1 p.2.2.1 k) 0 :=
    ((Jet.smoothPotential (C.b (p.1 6)) 0 0).differentiable (by simp) _).comp
      (f := fun t : ℝ => (upper p.1,(((p.2.1.1 + t • conformal p.1 k,0),
        p.2.2.1,0) : Spatial))) 0 (by fun_prop)
  rw [first,C.spatialDerivative ((C.smoothEnergy a).differentiableAt (by simp)),
    traceTensor,traceScalar,Jet.direction,firstJet,zero_smul]
  change -volumeAt p.1 * deriv (fun t : ℝ => Jet.potential _ _ _ _ (shifted p k t)) 0 = _
  simp_rw [C.shiftedValue a]
  congr 1
  simpa only [one_mul] using ((s.hasDerivAt.add_const
    (Jet.potential 0 (C.c (p.1 6)) (C.e (p.1 6)) (upper p.1) p.2)).fun_sub
      ((hasDerivAt_id' (0:ℝ)).mul_const (C.e (p.1 6)*raisedGrad p k))).deriv

end Coefficients
end Potential
end Gravity.ClockRecursion
