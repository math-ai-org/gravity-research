module
public import Gravity.ClockPotentialGeometry

/-! Scalar part of the unintegrated first and second spatial symbols. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff
open Jet (smooth adjoint partialGrad partialHess evaluate Triple Second)

namespace Potential
open Jet (Spatial firstJet secondJet hessianJet gradientJet)
open scoped Matrix.Norms.Operator
variable {f : Patch → Site} {g : Geometry} {x : Patch}

theorem pureScalar : tensor (axis 6) = 0 := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [tensor,axis,Pi.single_apply,slot]

namespace Coefficients
variable (C : Coefficients)

theorem secondScalar (p : Site) (i j : I) :
    C.second p (axis 6) i j = volumeAt p.1 * (C.e (p.1 6) * upper p.1 i j) := by
  have h : axis 6 6 = 1 := by simp [axis]
  simp [second,principalAt,pureScalar,principal,tr,raised,h]

def contraction (p : Site) (k : I) :=
  ∑ i, ∑ j, upper p.1 i j * Jet.christ (upper p.1) p.2.1.1 k i j

theorem gradientDirection (p : Site) (k : I) :
    HasDerivAt (fun t : ℝ => Jet.potential (C.b (p.1 6)) (C.c (p.1 6)) (C.e (p.1 6))
        (upper p.1) (p.2 + t • (firstJet 0 1 (gradientJet k),0)))
      (C.e (p.1 6) * contraction p k - 2 * C.c (p.1 6) * raisedGrad p k) 0 := by
  let u := fun i (t : ℝ) => p.2.1.2 i + t * gradientJet k i
  have d (i : I) : HasDerivAt (u i) (gradientJet k i) 0 := by
    simpa [u] using (((hasDerivAt_id' (0:ℝ)).mul_const (gradientJet k i)).const_add (p.2.1.2 i))
  let A := upper p.1
  let Γ := Jet.christ A p.2.1.1
  have h (i j : I) :=
    (((hasDerivAt_const (0:ℝ) (-C.b (p.1 6) * Jet.curv A p.2.1.1 p.2.2.1 i j)).fun_sub
      ((((hasDerivAt_const (0:ℝ) (p.2.2.2 j i)).fun_sub
        (HasDerivAt.fun_sum (u := Finset.univ) fun l _ =>
          (d l).const_mul (Γ l i j))).const_mul (C.e (p.1 6))))).fun_sub
      (((d i).fun_mul (d j)).const_mul (C.c (p.1 6)))).const_mul (A i j)
  have eq := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun j _ => h i j
  have s : (firstJet 0 1 (gradientJet k)).1 = 0 := by ext; simp [firstJet]
  have w : (firstJet 0 1 (gradientJet k)).2 = gradientJet k := by simp [firstJet]
  simp only [Jet.potential,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,s,w,
    smul_zero,add_zero,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  convert eq using 1
  have a (i j) := upperSym p.1 i j
  simp [contraction,raisedGrad,u,A,Γ,gradientJet,Pi.single_apply,mul_ite,ite_mul,
    mul_sub,mul_add,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.mul_sum]
  simp only [Fin.sum_univ_three,a]
  ring

theorem firstScalar {p : Site} (a : (metric p.1).PosDef) (k : I) :
    C.first p (axis 6) k =
      volumeAt p.1 * (-C.e (p.1 6) * contraction p k + 2*C.c (p.1 6)*raisedGrad p k) := by
  have h : axis 6 6 = 1 := by simp [axis]
  rw [first,C.spatialDerivative ((C.smoothEnergy a).differentiableAt (by simp)),
    pureScalar,h,Jet.direction,(C.gradientDirection p k).deriv]
  ring

end Coefficients
end Potential
end Gravity.ClockRecursion
