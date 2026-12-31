module
public import Gravity.TorusSpatialDerivative

noncomputable section
@[expose] public section
namespace Gravity.TorusCanonical
open TorusCauchy TorusSliceDiff TorusInduced
open TorusADM (Spatial normal Shift)
open TorusParseval (Torus)
open HarmonicJets (Index)
open scoped Matrix.Norms.Operator
open scoped Matrix

open TorusGauss TorusSpatialDerivative
open TorusGaussTrace (divergence scalar)
open TorusSliceMatter (volume norm grad)

/-! ADM constraints (2.9). For a moment density π = rP the
covariant divergence with one index lowered is r ∇ᵢ(Pq)ⁱⱼ,
since the volume density is parallel. -/

variable (B : ℝ) (D : Data) (z : Torus)

def P := B • (shape D z * (D.q z)⁻¹ - (shape D z).trace • (D.q z)⁻¹)
def lowered := P B D z * D.q z
def derivative (i : Fin 3) (F : Torus → Spatial) :=
  dx i F z + intrinsic D i z * F z - F z * intrinsic D i z

def H :=
  volume D z * ((lowered B D z * lowered B D z).trace / B -
    (lowered B D z).trace ^ 2 / (2 * B) - B * scalar D z) +
  (D.π z)^2 / (2 * volume D z) + volume D z / 2 * norm D z

def Hi (j : Fin 3) :=
  -2 * volume D z * (∑ i, derivative D z i (lowered B D) i j) + D.π z * grad D z j

def constraints := ∀ y, H B D y = 0 ∧ ∀ j, Hi B D y j = 0

theorem agrees :
    volume D z • P B D z = TorusADMFlux.momentum B (D.q z) (D.k z) := by
  rw [P,volume,smul_smul,mul_comm,TorusADMFlux.momentum,shape]

theorem lower :
    lowered B D z = B • (shape D z - (shape D z).trace • (1:Spatial)) := by
  simp only [lowered,P,Matrix.smul_mul,sub_mul,mul_assoc,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (D.positive z).det_pos.ne'),mul_one]

theorem kinetic (h : B ≠ 0) :
    (lowered B D z * lowered B D z).trace / B - (lowered B D z).trace ^ 2 / (2 * B) =
      B * ((shape D z * shape D z).trace - (shape D z).trace ^ 2) := by
  simp only [lower,Matrix.smul_mul,Matrix.mul_smul,sub_mul,mul_sub,mul_one,one_mul,
    Matrix.trace_smul,Matrix.trace_sub,Matrix.trace_one,Fintype.card_fin,smul_eq_mul]
  norm_num
  field_simp
  ring

variable {D} (a : Regular D)
include a

theorem covDerivative (i : Fin 3) :
    derivative D z i (lowered B D) =
    B • ((D.q z)⁻¹ * dCov D z i - ((D.q z)⁻¹ * dCov D z i).trace • (1:Spatial)) := by
  let M := (D.q z)⁻¹ * dCov D z i
  let L := intrinsic D i z
  let S := shape D z
  have h := dShape a z i
  have t : HasDerivAt (fun r => (shape D (move z i r)).trace) M.trace 0 := by
    have e : M.trace = (M - L * S + S * L).trace := by
      rw [Matrix.trace_add,Matrix.trace_sub,Matrix.trace_mul_comm L]
      ring
    rw [e]
    exact tr.hasFDerivAt.comp_hasDerivAt 0 h
  have p : dx i (lowered B D) z =
      B • (M - L * S + S * L - M.trace • (1:Spatial)) := by
    simp only [dx,lower]
    exact ((h.fun_sub (t.smul_const (1:Spatial))).const_smul B).deriv
  rw [derivative,p,lower]
  change B • (M - L * S + S * L - M.trace • (1:Spatial)) +
    L * (B • (S - S.trace • (1:Spatial))) - (B • (S - S.trace • (1:Spatial))) * L =
      B • (M - M.trace • (1:Spatial))
  simp only [Matrix.mul_smul,Matrix.smul_mul,mul_sub,sub_mul,mul_one,one_mul,
    smul_sub,smul_add]
  abel

theorem sumDerivative (j : Fin 3) :
    (∑ i, derivative D z i (lowered B D) i j) = B * divergence D z j := by
  simp only [covDerivative B z a,Matrix.smul_apply,smul_eq_mul,← Finset.mul_sum,
    Matrix.sub_apply,Finset.sum_sub_distrib,Matrix.one_apply,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simp only [divergence,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,component a,
    sub_mul,Finset.sum_sub_distrib]
  have e := (D.positive z).isHermitian.isSymm.inv
  have s (i j l : Fin 3) : cov D z i j l = cov D z i l j := by
    have w : (fun y => D.k y j l) = fun y => D.k y l j := funext fun y => D.symmetric y j l
    rw [cov,cov,w]
    congr 1
    exact Finset.sum_congr rfl fun b _ => by rw [D.symmetric z b l,D.symmetric z j b,add_comm]
  congr 1
  apply congrArg₂ (· - ·) <;> refine Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun l _ => ?_
  · rw [e.apply i l,mul_comm,s i l j]
  rw [e.apply i l,mul_comm,s j l i]

end Gravity.TorusCanonical
