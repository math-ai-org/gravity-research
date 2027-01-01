module
public import Gravity.ClockPrincipalPoint
public import Gravity.ClockPrincipalShift

/-! Separate the response to the Hessian of the lapse from the
response to its gradient. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff
open Jet (smooth adjoint partialGrad partialHess evaluate)
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {b : Patch → B} {v : Patch → X} {P : B → ℝ} {J : Prolongation B}
  {N M : Patch → ℝ}
variable [FiniteDimensional ℝ B] {H : B → X → ℝ} {z : B}
namespace SectionData
variable (q : SectionData B) {A : Symbol}
  (law : q.reads H) (bg : ∀ x, ∀ᶠ y in 𝓝 (q.b x), Regular H y ∧ H y 0 = -P y)
  (dp : ∀ x, DifferentiableAt ℝ P (q.b x)) (a : A.represents q.J P q.b)

include law bg dp a in
theorem readJet {x : Patch} (hx : x ∈ q.O) (w : X) (n : I → ℝ)
    (T : Matrix3) (sym : ∀ i j, T i j = T j i) :
    inertia H (q.b x) w
      (Geometry.encode (fun i j => T i j - ∑ k, q.g.Γ x k i j * n k)
        (∑ k, q.g.u x k * n k)) =
      ∑ l, (∑ i, ((∑ j, A.Q l i j x * T i j) + traceDrift (A.L l) (A.Q l) i x * n i)) * w l := by
  obtain ⟨N,M,h,r,e,g⟩ := realizedShift q.opened hx n T
  have hess (i j : I) : partialD j (Y N M i) x = T i j := by
    rw [g,Jet.symm,sym j i]
    ring
  have fc : q.g.cov (Y N M) x = fun i j => T i j - ∑ k, q.g.Γ x k i j * n k := by
    funext i j
    simp only [Geometry.cov,hess,e]
  simpa only [Geometry.shift,fc,Symbol.response,transport,component,e,hess] using
    q.atPoint law bg dp a h r x w

include law bg dp a in
theorem readTensor {x : Patch} (hx : x ∈ q.O) (w : X) (T : Matrix3)
    (sym : ∀ i j, T i j = T j i) :
    inertia H (q.b x) w (Geometry.encode T 0) =
      ∑ l, (∑ i, ∑ j, A.Q l i j x * T i j) * w l := by
  simpa using q.readJet law bg dp a hx w 0 T sym

include law bg dp a in
theorem readScalar {x : Patch} (hx : x ∈ q.O) (w : X) (k : I)
    (sym : ∀ i j, q.g.Γ x k i j = q.g.Γ x k j i) :
    inertia H (q.b x) w (axis 6) * q.g.u x k =
      ∑ l, ((∑ i, ∑ j, A.Q l i j x * q.g.Γ x k i j) +
        traceDrift (A.L l) (A.Q l) k x) * w l := by
  have e := q.readJet law bg dp a hx w (Jet.gradientJet k) (q.g.Γ x k) sym
  have r : Geometry.encode 0 (q.g.u x k) = q.g.u x k • axis 6 := by
    funext i
    fin_cases i <;> norm_num [Geometry.encode,axis,Pi.single_apply]
  simp only [Jet.gradientJet,Pi.single_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,sub_self,Finset.sum_add_distrib] at e
  change inertia H (q.b x) w (Geometry.encode 0 (q.g.u x k)) = _ at e
  rwa [r,map_smul,smul_eq_mul,mul_comm] at e

end SectionData
end Gravity.ClockRecursion
