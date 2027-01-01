module
public import Gravity.ClockPotentialInversion

/-! Test the two kinetic signs on the Legendre transform of H.
The trace-free velocity is specified in unit spatial norm. -/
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
variable [FiniteDimensional ℝ B] {F : Normal.Polynomial} {D : Set X} {P : X}

def positiveEnergy (π : B →L[ℝ] Site) (H : B → X → ℝ) (z : B) :=
  0 < quadratic H (z,axis 6) ∧
  ∃ w : X, w 6 = 0 ∧ tr (upper (π z).1) (tensor w) = 0 ∧
    normSq (upper (π z).1) (tensor w) = 1 ∧ 0 < quadratic H (z,w)

namespace OrderTwo
variable (d : OrderTwo π F H Ω) (op : IsOpen Ω) (s : scalarSymmetry π H Ω)
  (hz : z ∈ Ω) (positive : positiveEnergy π H z)
include d op s hz positive

theorem signs : 0 < F.coefficients.b ((π z).1 6) ∧ F.coefficients.c ((π z).1 6) < 0 := by
  obtain ⟨v,w,a,b,c,k⟩ := positive
  have r := d.range op
  have u : 0 < volumeAt (π z).1 := Real.sqrt_pos.mpr (d.positive hz).det_pos
  rw [r.secondOrder op hz,Coefficients.scalarKinetic,r.zeroE op s hz] at v
  rw [r.secondOrder op hz,Coefficients.kinetic] at k
  simp only [a,b,c] at k
  exact ⟨by simpa using pos_of_mul_pos_right k u.le,
    by simpa using pos_of_mul_pos_right v u.le⟩

omit positive in
theorem scalarUnit (unit : quadratic H (z,axis 6) = volumeAt (π z).1 / 2) :
    F.coefficients.c ((π z).1 6) = -1/2 := by
  have u : 0 < volumeAt (π z).1 := Real.sqrt_pos.mpr (d.positive hz).det_pos
  have r := d.range op
  rw [r.secondOrder op hz,Coefficients.scalarKinetic,r.zeroE op s hz,div_eq_mul_inv] at unit
  have h := mul_left_cancel₀ u.ne' unit
  simp at h
  linarith

theorem matchCoupling (unit : quadratic H (z,axis 6) = volumeAt (π z).1 / 2)
    (con : IsPreconnected D) (zero : 0 ∈ D) (ha : AnalyticOnNhd ℝ (H z) D) (hp : P ∈ D) :
    let b := F.coefficients.b ((π z).1 6)
    let U := F.coefficients.U ((π z).1 6)
    let w := momentum (H z) P
    ∃ g : ℝ, 0 < g ∧ b = 1 / (2*g^2) ∧
      shape (π z).1 w = (2*g^2) • (mixed (π z).1 P -
        ((mixed (π z).1 P).trace / 2) • (1 : Mat)) ∧
      P 6 = volumeAt (π z).1 * w 6 ∧ H z P = canonical b U (π z) P := by
  let b := F.coefficients.b ((π z).1 6)
  have norm := d.scalarUnit op s hz unit
  have t : 0 < b := (d.signs op s hz positive).1
  let g := Real.sqrt (1/(2*b))
  have j : 0 < 1/(2*b) := by positivity
  have k : 2*g^2 = b⁻¹ := by
    unfold g
    rw [Real.sq_sqrt j.le]
    field_simp
  have r := d.range op
  refine ⟨g, Real.sqrt_pos.mpr j,?_,?_,?_,r.normalized op hz con zero ha hp s t.ne' norm⟩
  · rw [k,one_div,inv_inv]
  · rw [k]
    exact invert t.ne' (r.mixedMomentum op hz con zero ha hp s)
  · rw [r.matterMomentum op hz con zero ha hp s,norm]
    ring

end OrderTwo
end Potential
end Gravity.ClockRecursion
