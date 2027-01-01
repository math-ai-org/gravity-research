module
public import Gravity.ClockLapse

/-! The unpenalized term yields the lapse and shift derivatives of
the boundary functional. The penalty contributes precisely the gauge
covector paired with the time column of the density variation. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockADM
open TorusConnection TorusShiftRate TorusDensitized TorusCotangent TorusNormalTrace
open TorusJetCoefficients (pairing flux)
open TorusADM (Split space Shift Spatial normal)
open TorusCoordinates (Mat)
open TorusPivot (Symmetric)
open HarmonicJets (Index Vec)
open scoped Matrix.Norms.Operator Matrix ContDiff Topology
variable {G : Mat} {N : ℝ} {β : Shift} {A C : Tensor}

def weight (C : Tensor) (β : Shift) (i : Index) := (C i).trace - 2 * ncol C β i 0

theorem normalWeight (a : Split G N β) (s : Symmetric G) (u : Sym A) :
    normal β ⬝ᵥ weight (gamma G A) β - N^2 * contracted G⁻¹ (gamma G A) 0 =
      TorusCotangent.div G (fun i => A i.succ) := by
  rw [TorusNormalTrace.contract a s,divergence a s u]
  simp only [dotProduct,weight,mul_sub,Finset.sum_sub_distrib,normalTrace,normalTime,
    mul_left_comm _ (2:ℝ),← Finset.mul_sum]
  have h := a.lapse
  field_simp
  ring

theorem spatialWeight (a : Split G N β) (s : Symmetric G) (u : Sym A) (i : Index) :
    change G A i 0 0 = H G 0 0 * weight (gamma G A) β i := by
  rw [derivative (negative a s) s u]
  have l (j : Index) : gamma G A i 0 j * H G j 0 =
      H G 0 0 * (gamma G A i 0 j * normal β j) := by
    rw [symH s j 0,timeRow a s j]; ring
  have r (j : Index) : H G 0 j * gamma G A i 0 j =
      H G 0 0 * (gamma G A i 0 j * normal β j) := by rw [timeRow a s j]; ring
  simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,
    Matrix.transpose_apply,l,r,weight,ncol,Matrix.mulVec,dotProduct,← Finset.mul_sum]
  ring

theorem contractDensity (a : Split G N β) (s : Symmetric G) (C : Tensor) :
    (∑ i, ∑ j, H G i j * C i 0 j) =
      -H G 0 0 * N^2 * contracted G⁻¹ C 0 := by
  have e : -H G 0 0 * N^2 = vol G := by
    rw [ratio a s,volEq a s]
    have h := a.lapse
    field_simp
  rw [e]
  simp only [H,Matrix.smul_apply,smul_eq_mul,contracted,Matrix.mul_apply,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [TorusADM.inverseSym a s i j]; ring

theorem swap {C : Tensor} (h : TorsionFree C) (v : Vec) (β : Shift) :
    (∑ i, ∑ j, normal β i * v j * C i 0 j) = v ⬝ᵥ fun i => ncol C β i 0 := by
  rw [Finset.sum_comm]
  simp only [ncol,Matrix.mulVec,dotProduct,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [h]; ring

theorem contraction (a : Split G N β) (s : Symmetric G) (h : TorsionFree C) (v : Vec) :
    (∑ i, ∑ j, fderiv ℝ H G (vertical G v) i j * C i 0 j) =
      v 0 * (-H G 0 0 * N^2 * contracted G⁻¹ C 0) -
      2 * H G 0 0 * (v ⬝ᵥ fun i => ncol C β i 0) := by
  rw [← contractDensity a s]
  have e (i j : Index) : fderiv ℝ H G (vertical G v) i j * C i 0 j =
      v 0 * (H G i j * C i 0 j) - (H G 0 0 * (v i * (C i 0 j * normal β j)) +
        H G 0 0 * (normal β i * v j * C i 0 j)) := by
    rw [density a s]; ring
  simp only [e,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,swap h]
  simp only [ncol,Matrix.mulVec,dotProduct]
  ring

end Gravity.ClockADM
