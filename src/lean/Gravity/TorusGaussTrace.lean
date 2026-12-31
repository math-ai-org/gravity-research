module
public import Gravity.TorusGauss

noncomputable section
@[expose] public section
namespace Gravity.TorusGaussTrace
open TorusCauchy TorusSliceDiff TorusInduced
open TorusADM (Spatial normal Shift)
open TorusParseval (Torus)
open HarmonicJets (Index)
open scoped Matrix.Norms.Operator
open scoped Matrix

open TorusGauss
open TorusSpatialConstraint (spatial)
open TorusCotangent (axes includeQ)
open TorusCoordinates (Mat)

variable (D : Data) (z : Torus)
def raised (i j : Fin 3) := curvature D z i j * (metric D z)⁻¹
def Skew := ∀ i j u v, raised D z i j u v = -raised D z i j v u
def scalar := ∑ i, ∑ j, ∑ l, riemann D z i j i l * (D.q z)⁻¹ l j
def divergence (j : Fin 3) := ∑ i, ∑ l, (cov D z i j l - cov D z j i l) * (D.q z)⁻¹ l i
def projected := spatial (metric D z)⁻¹ (curvature D z)
def alongNormal (v : HarmonicJets.Vec) := v 0 - ∑ i : Fin 3, D.β z i * v i.succ

variable {D}
theorem skew {X : TorusSpacetime.Field} {I : Set ℝ} (r : TorusInitialSlice.Starts D X)
    (s : TorusBianchi.Region I X) (t : (0:ℝ) ∈ I) : Skew D z := by
  intro i j u v
  simp only [raised,← TorusInitialSlice.curvature r s t,← TorusInitialSlice.metricValue r]
  have m := TorusBianchi.curvatureSkew s (p := (0,z)) t i.succ j.succ u v
  change (TorusBianchi.curvature X (0,z) i.succ j.succ *
    TorusDensitized.H (TorusCoordinateField.G X (0,z))) u v =
    -(TorusBianchi.curvature X (0,z) i.succ j.succ *
    TorusDensitized.H (TorusCoordinateField.G X (0,z))) v u at m
  simp only [TorusDensitized.H,Matrix.mul_smul,Matrix.smul_apply,smul_eq_mul,← mul_neg] at m
  exact mul_left_cancel₀ (TorusDensitized.positive (TorusJetDensity.regular
    (s.chart (0,z) t))).ne' m

theorem column (D : Data) (i j : Fin 3) (u : Index) (b : Fin 3) :
    raised D z i j u b.succ + D.β z b * raised D z i j u 0 =
      ∑ l : Fin 3, curvature D z i j u l.succ * (D.q z)⁻¹ l b := by
  have h : raised D z i j * (axes (D.β z))ᵀ =
      curvature D z i j * includeQ (D.q z)⁻¹ := by
    rw [raised,Matrix.mul_assoc,TorusCotangent.axisPair (split D z) (symmetry D z)]
    rfl
  have e := congrArg (fun Y : Matrix Index (Fin 3) ℝ => Y u b) h
  simp only [Matrix.mul_apply,Fin.sum_univ_succ (n := 3),Matrix.transpose_apply,axes,
    includeQ,Matrix.of_apply,Fin.cons_zero,Fin.cons_succ,Pi.zero_apply,mul_zero,zero_add,
    Matrix.one_apply,mul_ite,mul_one,Finset.sum_ite_eq,Finset.mem_univ,ite_true] at e
  rw [← e,add_comm,mul_comm (D.β z b)]

theorem lower (k : Skew D z) (i j : Fin 3) :
    raised D z i j i.succ 0 =
      -(∑ l : Fin 3, curvature D z i j 0 l.succ * (D.q z)⁻¹ l i) := by
  have e : raised D z i j 0 0 = 0 := by linarith [k i j 0 0]
  rw [← column,e,mul_zero,add_zero,k i j i.succ 0]

theorem momentum (a : Regular D) (k : Skew D z) (j : Fin 3) :
    -D.N z * projected D z j.succ = divergence D z j := by
  simp only [projected,spatial,Fin.cons_succ,divergence,← codazzi z a,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change -D.N z * raised D z i j i.succ 0 = _
  rw [lower z k,neg_mul_neg,Finset.mul_sum]
  simp only [mul_assoc]

theorem expand (k : Skew D z) (i j : Fin 3) :
    (∑ l : Fin 3, (curvature D z i j i.succ l.succ + D.β z i * curvature D z i j 0 l.succ)
      * (D.q z)⁻¹ l j) = raised D z i j i.succ j.succ +
      D.β z j * raised D z i j i.succ 0 + D.β z i * raised D z j i j.succ 0 := by
  have e : raised D z i j 0 0 = 0 := by linarith [k i j 0 0]
  have f : raised D z i j 0 j.succ = raised D z j i j.succ 0 := by
    have r : curvature D z i j = -curvature D z j i := by unfold curvature; abel
    rw [k i j 0 j.succ,raised,r,neg_mul,Matrix.neg_apply,neg_neg,raised]
  simp only [add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum,← column,e,mul_zero,
    add_zero,f]

theorem contraction (D : Data) (i j : Fin 3) :
    (∑ l, D.k z i l * (D.q z)⁻¹ l j) = shape D z j i := by
  rw [shape,Matrix.mul_apply]
  have s := (D.positive z).isHermitian.isSymm.inv
  exact Finset.sum_congr rfl fun l _ => by rw [D.symmetric z i l,s.apply l j,mul_comm]

theorem energy (a : Regular D) (k : Skew D z) :
    -2 * alongNormal D z (projected D z) =
      scalar D z + (shape D z).trace ^ 2 - (shape D z * shape D z).trace := by
  have e (i j : Fin 3) := (expand z k i j).symm
  simp only [gauss z a,sub_mul,add_mul,mul_assoc,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,← Finset.mul_sum,contraction] at e
  have f := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ =>
    Finset.sum_congr (s₁ := Finset.univ) rfl fun j _ => e i j
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib] at f
  rw [Finset.sum_comm (f := fun i j => D.β z j * raised D z i j i.succ 0)] at f
  simp only [← Finset.mul_sum] at f
  rw [← Finset.sum_mul] at f
  simp only [alongNormal,projected,spatial,Fin.cons_succ,Fin.cons_zero,scalar,
    Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  simp only [raised,Matrix.mul_apply] at f
  linarith

end Gravity.TorusGaussTrace
