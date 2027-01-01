module
public import Gravity.ClockSliceRead

/-! Recover all six independent components from the translated momentum
density. Off-diagonal readings include both entries of a symmetric pair. -/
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

open TorusCanonical (P lowered)
open GraphSites
open TorusGauss (shape)

def matrix (v : Fin 6 → ℝ) :=
  sym ![v 0,v 1,v 2,v 3 / 2,v 4 / 2,v 5 / 2]

theorem reconstruct {M : Spatial} (s : M.IsSymm) : matrix (pairs M) = M := by
  have e (i j : Fin 3) : (M i j + M j i)/2 = M i j := by rw [s.apply i j]; ring
  change sym ![M 0 0,M 1 1,M 2 2,(M 0 1+M 1 0)/2,(M 0 2+M 2 0)/2,
    (M 1 2+M 2 1)/2] = _
  rw [e,e,e]
  exact right s

theorem symP (B : ℝ) (D : Data) (z : Torus) : (P B D z).IsSymm := by
  have h : (D.k z)ᵀ = D.k z := Matrix.ext fun i j => D.symmetric z j i
  change (P B D z)ᵀ = _
  simp only [P,shape,Matrix.transpose_smul,Matrix.transpose_sub,Matrix.transpose_mul,
    (D.positive z).isHermitian.isSymm.inv.eq,h,Matrix.mul_assoc]

def recover (B : ℝ) (q : Spatial) (p : Fin 6 → ℝ) : Spatial :=
  let π := matrix p
  (B * Real.sqrt q.det)⁻¹ • (q * π * q - ((π * q).trace/2) • q)

theorem symmetric {q : Spatial} (s : q.IsSymm) (B : ℝ) (p : Fin 6 → ℝ) :
    (recover B q p).IsSymm := by
  have h : (matrix p).IsSymm := GraphSites.symmetric _
  change (recover B q p)ᵀ = _
  simp only [recover,Matrix.transpose_smul,Matrix.transpose_sub,Matrix.transpose_mul,
    s.eq,h.eq,Matrix.mul_assoc]

theorem loweredTrace (B : ℝ) (D : Data) (z : Torus) :
    (lowered B D z).trace = -2 * B * (shape D z).trace := by
  rw [TorusCanonical.lower,Matrix.trace_smul,Matrix.trace_sub,Matrix.trace_smul,
    Matrix.trace_one,Fintype.card_fin]
  norm_num
  ring

theorem recoverP {B : ℝ} (nz : B ≠ 0) (D : Data) (z : Torus) :
    recover B (D.q z) (pairs (TorusSliceMatter.volume D z • P B D z)) = D.k z := by
  let r := TorusSliceMatter.volume D z
  have pos : 0 < r := TorusSliceMatter.positive D z
  have sym : (r • P B D z).IsSymm := by
    change (r • P B D z)ᵀ = _
    rw [Matrix.transpose_smul,(symP B D z).eq]
  have det := isUnit_iff_ne_zero.mpr (D.positive z).det_pos.ne'
  have e : D.q z * (r • P B D z) * D.q z =
      r • B • (D.k z - (shape D z).trace • D.q z) := by
    rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc,
      ← show lowered B D z = P B D z * D.q z from rfl,TorusCanonical.lower,
      Matrix.mul_smul,mul_sub,Matrix.mul_smul,mul_one,shape,← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ det,one_mul]
  rw [recover,reconstruct sym]
  dsimp only
  rw [e,Matrix.smul_mul,← show lowered B D z = P B D z * D.q z from rfl,Matrix.trace_smul,
    loweredTrace]
  change (B*r)⁻¹ • (r • B • (D.k z - (shape D z).trace • D.q z) -
    (r * (-2 * B * (shape D z).trace) / 2) • D.q z) = _
  ext i j
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply]
  field_simp
  ring

end Gravity.ClockSlice
