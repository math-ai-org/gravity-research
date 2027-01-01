module
public import Gravity.ClockPotentialConjugacy

/-! Convert the seven canonical covectors into the metric momentum
density and scalar momentum. Off-diagonal entries occur twice in π:K. -/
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

def density (P : X) : Mat :=
  Matrix.of fun i j => P (slot i j) / (if i = j then 2 else 4)

theorem densitySym (P : X) : (density P).IsSymm := by
  ext i j
  simp [density,swap i j,eq_comm]

theorem extract {T : Matrix3} (s : sym T) (i j : I) :
    (∑ a, ∑ b, T a b * tensor (axis (slot i j)) a b) =
      (if i = j then 1 else 2) * T i j := by
  have h (a b) := s a b
  fin_cases i <;> fin_cases j <;>
    simp [tensor,axis,slot,Pi.single_apply,Fin.sum_univ_three,h,two_mul] <;> grind

theorem extractAxis (i j : I) : axis (slot i j) 6 = 0 := by
  fin_cases i <;> fin_cases j <;> simp [axis,slot,Pi.single_apply]

theorem metricAxis (i j : I) :
    Geometry.encode (tensor (axis (slot i j))) 0 = axis (slot i j) := by
  simpa [extractAxis] using (split (axis (slot i j))).symm

variable [FiniteDimensional ℝ B] {D : Set X} {P : X}
namespace chartRange
variable (r : chartRange π C H Ω) (op : IsOpen Ω) (hz : z ∈ Ω)
  (con : IsPreconnected D) (zero : 0 ∈ D) (ha : AnalyticOnNhd ℝ (H z) D) (hp : P ∈ D)

include r op hz con zero ha hp

theorem tensorMomentum (i j : I) :
    density P i j = C.second (π z) (momentum (H z) P) i j / 2 := by
  obtain ⟨q,e,_,m,_⟩ := r z hz
  let v := axis (slot i j)
  have a := m.tensorInertia q.inside (momentum (H z) P) (tensor v) (symmetric v)
  rw [e,metricAxis,← r.conjugacy op hz con zero ha hp,extract (C.secondSym _ _) i j] at a
  have b : ∑ l, P l * axis (slot i j) l = P (slot i j) := by
    simp [axis,Pi.single_apply,mul_ite]
  rw [b] at a
  rw [density,Matrix.of_apply,a]
  split <;> ring

end chartRange
end Potential
end Gravity.ClockRecursion
