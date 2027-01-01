module
public import Gravity.ClockPotentialTrace

/-! Variation of the connection for a pure trace velocity. -/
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

def conformal (u : X) (k : I) : Triple := fun i => gradientJet k i • covariant u

theorem deltaGamma (h : (metric u).PosDef) (k a i j : I) :
    Jet.christ (upper u) (conformal u k) a i j =
      gradientJet k i * (if a = j then 1 else 0) +
      gradientJet k j * (if a = i then 1 else 0) - upper u a k * covariant u i j := by
  simp only [Jet.christ,Jet.lower,conformal,Pi.smul_apply,smul_eq_mul,mul_sub,mul_add,
    Finset.sum_sub_distrib,Finset.sum_add_distrib]
  have s (l j) : (∑ d, upper u a d * (gradientJet k l * covariant u d j)) =
      gradientJet k l * (if a = j then 1 else 0) := by
    rw [← leftInv h,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [s,s]
  simp [gradientJet,Pi.single_apply,mul_ite,ite_mul]

theorem contractGamma (h : (metric u).PosDef) (k a : I) :
    ∑ i, ∑ j, upper u i j * Jet.christ (upper u) (conformal u k) a i j =
      -upper u k a := by
  have l (i j : I) : upper u i j * (upper u a k * covariant u i j) =
      upper u a k * (upper u i j * covariant u i j) := by ring
  simp only [deltaGamma h,mul_sub,mul_add,l,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  have e : (∑ i, ∑ j, upper u a k * (upper u i j * covariant u i j)) = upper u a k * 3 :=
    by rw [← traceMetric h,tr]; simp only [Finset.mul_sum]
  rw [e]
  simp [gradientJet,Pi.single_apply,mul_ite,upperSym u a k]
  ring

theorem weightedGamma (h : (metric u).PosDef) (k : I) (v : I → ℝ) :
    ∑ i, ∑ j, upper u i j * (∑ a, Jet.christ (upper u) (conformal u k) a i j * v a) =
      -∑ a, upper u k a * v a := by
  simp only [Finset.mul_sum,← mul_assoc]
  calc
    _ = ∑ a, (∑ i, ∑ j, upper u i j * Jet.christ (upper u) (conformal u k) a i j) * v a := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm (f := fun a i => ∑ j, upper u i j *
        Jet.christ (upper u) (conformal u k) a i j * v a)]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by simp [contractGamma h]

end Potential
end Gravity.ClockRecursion
