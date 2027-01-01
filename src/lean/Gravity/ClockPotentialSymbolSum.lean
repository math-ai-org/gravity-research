module
public import Gravity.ClockPotentialTrace

/-! Reassemble the measured scalar response before comparing two sites.
The test velocity is held constant in the spatial derivative. -/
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

theorem rateSum {F : Fin 7 → Patch → ℝ} (s : ∀ i, smooth (F i)) (w : X) (j : I) (x : Patch) :
    ∑ i, partialD j (F i) x * w i =
      partialD j (fun y => ∑ i, F i y * w i) x := by
  have h := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (((s i).differentiable (by simp) x).hasFDerivAt.mul_const (w i))
  rw [partialD,h.fderiv]
  simp [partialD,mul_comm]

variable [FiniteDimensional ℝ B] {x : Patch}
namespace Model
variable (m : Model π C H q)

omit [FiniteDimensional ℝ B] in
include m in
theorem rate (w : X) (k j : I) (x : Patch) :
    ∑ i, partialD j (fun y => C.second (π (q.b y)) (axis i) k j) x * w i =
      partialD j (fun y => C.second (π (q.b y)) w k j) x := by
  let F := fun i y => C.second (π (q.b y)) (axis i) k j
  have s (i) : smooth (F i) := (C.symbol (π.contDiff.comp q.smooth) m.positive).q i k j
  have e (y) : ∑ i, F i y * w i = C.second (π (q.b y)) w k j :=
    C.secondExpand (m.positive y) w _ _
  change ∑ i, partialD j (F i) x * w i = _
  rw [rateSum s]
  simp_rw [e]

include m in
theorem response (hx : x ∈ q.O) (a : At (π ∘ q.b) q.g x) (w : X) (k : I) :
    inertia H (q.b x) w (axis 6) * q.g.u x k =
      (∑ i, ∑ j, C.second (π (q.b x)) w i j * q.g.Γ x k i j) +
      (2 * (∑ j, partialD j (fun y => C.second (π (q.b y)) w k j) x) -
          C.first (π (q.b x)) w k) := by
  have l := m.scalarLaw hx w k (a.symmetricΓ k)
  have h := m.tensorLaw hx w _ (a.symmetricΓ k)
  rw [m.tensorInertia hx _ _ (a.symmetricΓ k)] at h
  simp only [add_mul,sub_mul,mul_assoc (2:ℝ),Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,C.firstExpand] at l
  rw [l,h]
  congr 3
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => m.rate _ _ _ _

end Model
end Potential
end Gravity.ClockRecursion
