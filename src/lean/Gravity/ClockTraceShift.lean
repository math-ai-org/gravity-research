module
public import Gravity.ClockGaussPulse

/-! Keep the pure trace correction from the gauge term in the canonical
momenta. Its gradient contributes to the spatial constraint. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockSlice
open TorusPartial TorusCoordinateField TorusBianchi
open TorusSpacetime (Field)
open HarmonicJets (Index Vec)
open TorusParseval (Torus)
open TorusADMOpen (time drift)
open TorusCauchy (Data dx lie)
open TorusADM (space Split Shift Spatial)
open TorusCoordinates (Mat)
open ClockADM (chartAt)
open Set Filter Topology
open scoped Matrix.Norms.Operator Matrix
variable {X : Field} {t : ℝ}
open TorusCanonical TorusGauss TorusSliceDiff TorusSpatialDerivative
open TorusSliceMatter (volume)
variable {D : Data}

def adjust (D : Data) (k : Torus → ℝ) : Data := { D with
  k := fun z => D.k z + k z • D.q z
  symmetric := fun z i j => by simp [D.symmetric z i j,TorusCauchy.qSym D z i j] }

theorem shapeAdd (D : Data) (k : Torus → ℝ) (z : Torus) :
    shape (adjust D k) z = shape D z + k z • (1 : Spatial) := by
  change (D.q z)⁻¹ * (D.k z + k z • D.q z) = _
  rw [mul_add,Matrix.mul_smul,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr
    (D.positive z).det_pos.ne')]
  rfl

theorem lowerAdd (B : ℝ) (D : Data) (k : Torus → ℝ) (z : Torus) :
    lowered B (adjust D k) z = lowered B D z - (2*B*k z) • (1 : Spatial) := by
  rw [TorusCanonical.lower,TorusCanonical.lower,shapeAdd,Matrix.trace_add,
    Matrix.trace_smul,Matrix.trace_one,Fintype.card_fin]
  ext i j
  simp only [Matrix.smul_apply,Matrix.sub_apply,Matrix.add_apply,smul_eq_mul,Nat.cast_ofNat]
  ring

theorem energyAdd {B : ℝ} (nz : B ≠ 0) (D : Data) (k : Torus → ℝ) (z : Torus) :
    H B (adjust D k) z = H B D z +
      TorusSliceMatter.volume D z * B * (-4 * (shape D z).trace - 6*k z) * k z := by
  rw [H,H,kinetic _ _ _ nz,kinetic _ _ _ nz,shapeAdd]
  change TorusSliceMatter.volume D z * (B * (((shape D z + k z • (1 : Spatial)) *
    (shape D z + k z • (1 : Spatial))).trace - (shape D z + k z • (1 : Spatial)).trace ^ 2)
    - B * TorusGaussTrace.scalar D z) + D.π z ^ 2 / (2 * TorusSliceMatter.volume D z) +
    TorusSliceMatter.volume D z / 2 * TorusSliceMatter.norm D z = _
  simp only [add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,
    Matrix.trace_add,Matrix.trace_smul,Matrix.trace_one,Fintype.card_fin,smul_eq_mul,Nat.cast_ofNat]
  ring

theorem lowerDiff (a : Regular D) (B : ℝ) : Diff (lowered B D) := by
  intro z i
  have h := dShape a z i
  simp only [TorusCanonical.lower]
  exact (h.differentiableAt.sub ((tr.differentiableAt.comp 0 h.differentiableAt).smul
    (differentiableAt_const (1 : Spatial)))).const_smul B

theorem derivativeAdd (a : Regular D) (B : ℝ) {k : Torus → ℝ} (dk : Diff k)
    (z : Torus) (i : Fin 3) :
    derivative (adjust D k) z i (lowered B (adjust D k)) =
      derivative D z i (lowered B D) - (2*B*dx i k z) • (1:Spatial) := by
  have e : dx i (lowered B (adjust D k)) z =
      dx i (lowered B D) z - (2*B*dx i k z) • (1:Spatial) := by
    simp only [dx,lowerAdd]
    exact ((TorusSliceDiff.along (lowerDiff a B) z i).fun_sub
      (((TorusSliceDiff.along dk z i).const_mul (2*B)).smul_const (1:Spatial))).deriv
  rw [derivative,derivative,e,lowerAdd]
  rw [show TorusInduced.intrinsic (adjust D k) = TorusInduced.intrinsic D from rfl]
  simp only [mul_sub,sub_mul,Matrix.mul_smul,Matrix.smul_mul,mul_one,one_mul]
  abel

theorem momentumAdd (a : Regular D) (B : ℝ) {k : Torus → ℝ} (dk : Diff k)
    (z : Torus) (i : Fin 3) :
    Hi B (adjust D k) z i = Hi B D z i +
      4 * B * TorusSliceMatter.volume D z * dx i k z := by
  simp only [Hi,derivativeAdd a B dk,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.one_apply,mul_ite,mul_one,mul_zero,Finset.sum_sub_distrib,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]
  rw [show TorusSliceMatter.volume (adjust D k) z = TorusSliceMatter.volume D z from rfl,
    show (adjust D k).π = D.π from rfl,
    show TorusSliceMatter.grad (adjust D k) = TorusSliceMatter.grad D from rfl]
  ring

end Gravity.ClockSlice
