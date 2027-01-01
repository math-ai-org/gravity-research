module
public import Gravity.ClockBoundary

/-! The unpenalized spatial momentum identity holds away from the
harmonic surface. The contracted connection term in the flux cancels
the corresponding term in the shift divergence. -/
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

open TorusADMFlux (second momentum)

theorem full (a : Split G N β) (s : Symmetric G) (u : Sym A) (B : ℝ) :
    pairing (flux B (gamma G A) 0 0) (H G) = B * H G 0 0 *
      (TorusCotangent.div G (fun i => A i.succ) +
        2*N^2 * spatialTrace (space G)⁻¹ (gamma G A)) := by
  have t : (∑ i, H G i 0 * (gamma G A i).trace) =
      H G 0 0 * normalTrace (gamma G A) β := by
    rw [normalTrace,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [symH s i 0,timeRow a s i,mul_assoc]
  rw [paired,t,contractDensity a s,TorusNormalTrace.contract a s,divergence a s u]
  have hn := a.lapse
  field_simp
  ring

theorem bare (a : Split G N β) (s : Symmetric G) (u : Sym A) (B : ℝ)
    {Y : Spatial} (y : Y.IsSymm) :
    pairing (flux B (gamma G A) 0 0) (fderiv ℝ H G (lift β Y)) -
      B * (fderiv ℝ H G (lift β Y)) 0 0 * TorusCotangent.div G (fun i => A i.succ) =
    (momentum B (space G) (second N (gamma G A)) * Y).trace := by
  have z : (H G * lift β Y * G⁻¹) 0 0 = 0 := by
    rw [H,Matrix.smul_mul,Matrix.smul_mul,product a s,Matrix.smul_apply,Matrix.mul_apply]
    simp [includeQ]
  rw [TorusDensitized.variation (negative a s),TorusCotangent.trace a s,map_sub,map_smul,
    smul_eq_mul,full a s u B,TorusADMFlux.part a s B Y y,Matrix.sub_apply,z,sub_zero,
    Matrix.smul_apply,smul_eq_mul,ratio a s,volEq a s,TorusADMFlux.action (torsion G u)]
  have p := a.lapse
  field_simp
  ring

theorem columnSpace (a : Split G N β) (s : Symmetric G) (Y : Spatial) (i : Index) :
    fderiv ℝ H G (lift β Y) i 0 = ((space G)⁻¹ * Y).trace / 2 * H G 0 0 * normal β i := by
  have z : (H G * lift β Y * G⁻¹) i 0 = 0 := by
    rw [H,Matrix.smul_mul,Matrix.smul_mul,product a s,Matrix.smul_apply,Matrix.mul_apply]
    simp [includeQ]
  rw [TorusDensitized.variation (negative a s),TorusCotangent.trace a s,
    Matrix.sub_apply,z,sub_zero,Matrix.smul_apply,smul_eq_mul,symH s i 0,timeRow a s i,mul_assoc]

theorem physical (a : Split G N β) (s : Symmetric G) (u : Sym A) (B : ℝ)
    (c : Vec) {Y : Spatial} (y : Y.IsSymm) :
    pairing (flux B (gamma G A) c 0) (fderiv ℝ H G (lift β Y)) -
      B * (fderiv ℝ H G (lift β Y)) 0 0 * TorusCotangent.div G (fun i => A i.succ) =
    (momentum B (space G) (second N (gamma G A)) * Y).trace +
      B * H G 0 0 * (normal β ⬝ᵥ c) / 2 * ((space G)⁻¹ * Y).trace := by
  rw [← bare a s u B y,extra,add_sub_right_comm]
  congr 1
  rw [dotProduct,Finset.mul_sum,Finset.sum_div,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by rw [columnSpace a s];ring

end Gravity.ClockADM
