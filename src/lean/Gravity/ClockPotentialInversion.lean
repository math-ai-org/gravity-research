module
public import Gravity.ClockPotentialFlux

/-! Invert the trace reversal in three dimensions and compute the
kinetic energy in the canonical variables. -/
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
open scoped Matrix
variable {u w : X}

variable {P : X} {b : ℝ}

theorem invert {A M : Mat} (nz : b ≠ 0) (t : M = b • (A - A.trace • (1 : Mat))) :
    A = b⁻¹ • (M - (M.trace/2) • (1 : Mat)) := by
  have c : M.trace / 2 = -(b * A.trace) := by
    rw [t,Matrix.trace_smul,Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_one,smul_eq_mul,
      smul_eq_mul]
    norm_num [I]
    ring
  rw [c,t,neg_smul,sub_neg_eq_add,← smul_smul,← smul_add,sub_add_cancel,inv_smul_smul₀ nz]

theorem deWitt {A M : Mat} (nz : b ≠ 0) (t : M = b • (A - A.trace • (1 : Mat))) :
    (M*M).trace / b - M.trace ^ 2 / (2*b) =
      b * ((A*A).trace - A.trace^2) := by
  simp only [t,Matrix.smul_mul,Matrix.mul_smul,sub_mul,mul_sub,mul_one,one_mul,
    Matrix.trace_smul,Matrix.trace_sub,Matrix.trace_one,Fintype.card_fin,smul_eq_mul]
  norm_num [I]
  field_simp
  ring

def gravitational (b : ℝ) (u P : X) :=
  (mixed u P * mixed u P).trace / b - (mixed u P).trace ^ 2 / (2*b)

def canonical (b U : ℝ) (p : Site) (P : X) :=
  volumeAt p.1 * (gravitational b p.1 P - b * tr (upper p.1) (Normal.ricci p)) +
    (P 6)^2 / (2 * volumeAt p.1) + volumeAt p.1 / 2 * tr (upper p.1) (Normal.outer p.2.1.2) +
    volumeAt p.1 * U

variable [FiniteDimensional ℝ B] {D : Set X} {P : X}
namespace chartRange
variable (r : chartRange π C H Ω) (op : IsOpen Ω) (hz : z ∈ Ω)
  (con : IsPreconnected D) (zero : 0 ∈ D) (ha : AnalyticOnNhd ℝ (H z) D) (hp : P ∈ D)
variable (s : scalarSymmetry π H Ω)
include r op hz con zero ha hp s

theorem normalized (nz : C.b ((π z).1 6) ≠ 0) (c : C.c ((π z).1 6) = -1/2) :
    H z P = canonical (C.b ((π z).1 6)) (C.U ((π z).1 6)) (π z) P := by
  have v := r.matterMomentum op hz con zero ha hp s
  have t := deWitt nz (r.mixedMomentum op hz con zero ha hp s)
  rw [shapeTrace,shapeSquare] at t
  rw [r.kineticEnergy op hz con zero ha hp,invariantDensity,canonical,gravitational,t,v,c]
  have e : deriv C.e ((π z).1 6) = 0 := by simp [r.zeroE op s hz]
  have a : C.e ((π z).1 6) = 0 := by rw [r.zeroE op s hz]; rfl
  have pos : 0 < volumeAt (π z).1 := Real.sqrt_pos.mpr (r.positive hz).det_pos
  simp only [Coefficients.kinetic,a,e,c]
  field_simp
  ring

end chartRange
end Potential
end Gravity.ClockRecursion
