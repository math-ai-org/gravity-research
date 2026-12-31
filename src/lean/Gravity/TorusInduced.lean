module
public import Gravity.TorusSliceDiff

/-! Recover k and the intrinsic Christoffel symbols directly from
the supplied slice data. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusInduced
open TorusCauchy TorusSliceDiff
open TorusADM (Spatial normal)
open TorusParseval (Torus)
open TorusConnection (lower)
open scoped Matrix.Norms.Operator
open scoped Matrix

def firstKind (D : Data) (z : Torus) (i j k : Fin 3) :=
  (dx i (fun y => D.q y j k) z + dx k (fun y => D.q y j i) z -
    dx j (fun y => D.q y i k) z) / 2

def intrinsic (D : Data) (i : Fin 3) (z : Torus) : Spatial :=
  (D.q z)⁻¹ * Matrix.of (firstKind D z i)

variable {D : Data} (a : Regular D) (z : Torus)
include a

theorem space (i j k : Fin 3) :
    lower (first D z) i.succ j.succ k.succ = firstKind D z i j k := by
  simp only [lower,Matrix.of_apply,direction,firstKind,dq a]

theorem time (i j : Fin 3) :
    lower (first D z) i.succ 0 j.succ =
      -D.N z * D.k z i j + ∑ k, D.β z k * firstKind D z i k j := by
  have e (l k : Fin 3) := symmetric a z l.succ 0 k.succ
  have f (l k : Fin 3) : first D z l.succ 0 k.succ =
      ∑ b, (dx l (fun y => D.q y k b) z * D.β z b + D.q z k b * dx l (fun y => D.β y b) z) :=
    (e l k).trans (by rw [direction,timeSpace a])
  rw [lower,Matrix.of_apply,f,f,fixed,lie]
  have h (i j k : Fin 3) : dx i (fun y => D.q y j k) z = dx i (fun y => D.q y k j) z :=
    congrArg (fun u => dx i u z) (funext fun y => qSym D y j k)
  have g (k : Fin 3) :
      (dx i (fun y => D.q y j k) z * D.β z k + D.q z j k * dx i (fun y => D.β y k) z) +
      (dx j (fun y => D.q y i k) z * D.β z k + D.q z i k * dx j (fun y => D.β y k) z) -
      (D.β z k * dx k (fun y => D.q y i j) z + D.q z k j * dx i (fun y => D.β y k) z +
        D.q z i k * dx j (fun y => D.β y k) z) = 2 * (D.β z k * firstKind D z i k j) := by
    rw [firstKind,h i j k,h j i k,qSym D z j k]
    ring
  have u := Finset.sum_congr (s₁ := Finset.univ) rfl (fun k _ => g k)
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at u
  linarith

theorem extrinsic (i j : Fin 3) :
    D.N z * connection D i z 0 j.succ = D.k z i j := by
  rw [connection,TorusConnection.gamma,Matrix.mul_apply,Fin.sum_univ_succ (n := 3)]
  simp only [TorusADM.inverseTime (split D z) (symmetry D z),normal,Fin.cons_succ,
    Fin.cons_zero,Pi.neg_apply,neg_neg,space a,time a]
  simp only [div_mul_eq_mul_div,← Finset.sum_div]
  have p := D.lapse z
  field_simp
  ring

theorem project (i j k : Fin 3) :
    connection D i z j.succ k.succ + D.β z j * connection D i z 0 k.succ =
      intrinsic D i z j k := by
  have p (l : Fin 3) :
      (D.q z *ᵥ (fun b : Fin 3 =>
        connection D i z b.succ k.succ + D.β z b * connection D i z 0 k.succ)) l =
      firstKind D z i l k := by
    have e : metric D z * connection D i z = lower (first D z) i.succ := by
      rw [connection,TorusConnection.gamma,← mul_assoc,Matrix.mul_nonsing_inv _
        (TorusADM.invertible (split D z) (symmetry D z)),one_mul]
    rw [← space a,← e,Matrix.mul_apply,Fin.sum_univ_succ (n := 3)]
    change _ = (D.q z *ᵥ D.β z) l * _ + ∑ b, D.q z l b * _
    simp only [Matrix.mulVec,dotProduct,mul_add,Finset.sum_mul,Finset.sum_add_distrib,mul_assoc]
    rw [add_comm]
  have r := congrArg (fun v => ((D.q z)⁻¹ *ᵥ v) j) (funext p)
  rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr
    (D.positive z).det_pos.ne'),Matrix.one_mulVec] at r
  exact r

end Gravity.TorusInduced
