module
public import Gravity.TorusInduced

noncomputable section
@[expose] public section
namespace Gravity.TorusGauss
open TorusCauchy TorusSliceDiff TorusInduced
open TorusADM (Spatial normal Shift)
open TorusParseval (Torus)
open HarmonicJets (Index)
open scoped Matrix.Norms.Operator
open scoped Matrix

variable (D : Data) (z : Torus)
def raw (i j : Fin 3) :=
  dx i (connection D j) z + connection D i z * connection D j z

def localTerm (i j b l : Fin 3) :=
  dx i (fun y => intrinsic D j y b l) z + (intrinsic D i z * intrinsic D j z) b l

def mixed (i j l : Fin 3) :=
  dx i (fun y => D.k y j l) z + ∑ b, D.k z i b * intrinsic D j z b l

def shape := (D.q z)⁻¹ * D.k z

def riemann (i j b l : Fin 3) := localTerm D z i j b l - localTerm D z j i b l

def cov (i j l : Fin 3) :=
  dx i (fun y => D.k y j l) z -
    ∑ b, (intrinsic D i z b j * D.k z b l + intrinsic D i z b l * D.k z j b)

variable {D} (a : Regular D)
include a

theorem diff (i j : Fin 3) (u v : Index) :
    HasDerivAt (fun r => connection D j (move z i r) u v)
      (dx i (connection D j) z u v) 0 :=
  (TorusDensitized.entry u v).hasFDerivAt.comp_hasDerivAt 0 (along (a.connection j) z i)

theorem induced (i j b l : Fin 3) :
    dx i (fun y => intrinsic D j y b l) z =
      dx i (connection D j) z b.succ l.succ +
      (dx i (fun y => D.β y b) z * connection D j z 0 l.succ +
          D.β z b * dx i (connection D j) z 0 l.succ) := by
  have h := (diff z a i j b.succ l.succ).fun_add
    ((beta a z i b).fun_mul (diff z a i j 0 l.succ))
  simp only [zero,project a] at h
  exact h.deriv

theorem second (i j l : Fin 3) :
    dx i (fun y => D.k y j l) z =
      D.N z * (connection D i z *ᵥ normal (D.β z)) 0 * connection D j z 0 l.succ +
      D.N z * dx i (connection D j) z 0 l.succ := by
  have h := (lapse a z i).fun_mul (diff z a i j 0 l.succ)
  simp only [zero,extrinsic a] at h
  exact h.deriv

theorem compose (i j : Fin 3) (u : Index) (l : Fin 3) :
    (connection D i z * connection D j z) u l.succ =
      (connection D i z *ᵥ normal (D.β z)) u * connection D j z 0 l.succ +
        ∑ b, connection D i z u b.succ * intrinsic D j z b l := by
  simp only [Matrix.mul_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ (n := 3),
    normal,Fin.cons_zero,Fin.cons_succ,Pi.neg_apply,← project a,
    mul_add,add_mul,Finset.sum_mul,Finset.sum_add_distrib,mul_neg,neg_mul,
    Finset.sum_neg_distrib,mul_assoc]
  ring

theorem rawTime (i j l : Fin 3) :
    D.N z * raw D z i j 0 l.succ = mixed D z i j l := by
  rw [mixed,second z a,raw,Matrix.add_apply,compose z a]
  simp only [← extrinsic a,mul_add,Finset.mul_sum,mul_assoc]
  ring

theorem rawSpace (i j b l : Fin 3) :
    raw D z i j b.succ l.succ + D.β z b * raw D z i j 0 l.succ =
    localTerm D z i j b l + shape D z b i * D.k z j l := by
  have e : shape D z b i = D.N z * ∑ k : Fin 3,
      (D.q z)⁻¹ b k * connection D i z 0 k.succ := by
    rw [shape,Matrix.mul_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [D.symmetric z k i,← extrinsic a];ring
  have f : (intrinsic D i z * intrinsic D j z) b l =
      (∑ k, connection D i z b.succ k.succ * intrinsic D j z k l) +
      D.β z b * (∑ k, connection D i z 0 k.succ * intrinsic D j z k l) := by
    rw [Matrix.mul_apply,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [← project a z i];ring
  simp only [raw,Matrix.add_apply,compose z a,localTerm,induced z a,f,rate a,e,
    ← extrinsic a z j l]
  ring

theorem gauss (i j b l : Fin 3) :
    curvature D z i j b.succ l.succ + D.β z b * curvature D z i j 0 l.succ =
      riemann D z i j b l + shape D z b i * D.k z j l - shape D z b j * D.k z i l := by
  have h := congrArg₂ (· - ·) (rawSpace z a i j b l) (rawSpace z a j i b l)
  simp only [raw,Matrix.add_apply] at h
  simp only [curvature,Matrix.add_apply,Matrix.sub_apply,riemann]
  linarith

omit a in
theorem torsion (D : Data) (i j b : Fin 3) :
    intrinsic D i z b j = intrinsic D j z b i := by
  simp only [intrinsic,Matrix.mul_apply,Matrix.of_apply,firstKind]
  have e : (fun y => D.q y i j) = fun y => D.q y j i := funext fun y => qSym D y i j
  rw [e]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem codazzi (i j l : Fin 3) :
    D.N z * curvature D z i j 0 l.succ = cov D z i j l - cov D z j i l := by
  have h := congrArg₂ (· - ·) (rawTime z a i j l) (rawTime z a j i l)
  simp only [raw,Matrix.add_apply,mixed] at h
  simp only [curvature,Matrix.add_apply,Matrix.sub_apply,cov,Finset.sum_add_distrib,
    torsion z D i j]
  simp only [mul_comm (intrinsic D _ z _ l)]
  linarith

end Gravity.TorusGauss
