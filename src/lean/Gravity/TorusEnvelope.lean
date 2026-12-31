module
public import Gravity.TorusJetSmooth

/-! The exact quadratic remainder has zero differential on the
diagonal. This permits differentiation at fixed connection and
fixed gauge covector without treating either as a background field. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusEnvelope
open HarmonicJets (Index)
open TorusLocal TorusJetDensity TorusPalatini TorusDensitized
open scoped Matrix.Norms.Operator
open scoped Matrix ContDiff Topology

variable {x : Point} {f g : Point → ℝ}

def Vanish (x : Point) (f : Point → ℝ) := f x = 0 ∧ HasFDerivAt f (0 : Point →L[ℝ] ℝ) x

theorem product (a : DifferentiableAt ℝ f x) (b : DifferentiableAt ℝ g x)
    (u : f x = 0) (v : g x = 0) : Vanish x (fun y => f y * g y) := by
  refine ⟨by dsimp only; rw [u,zero_mul],?_⟩
  simpa only [u,v,zero_smul,add_zero] using a.hasFDerivAt.fun_mul b.hasFDerivAt

theorem weight (a : DifferentiableAt ℝ f x) (b : Vanish x g) :
    Vanish x (fun y => f y * g y) := by
  refine ⟨by dsimp only; rw [b.1,mul_zero],?_⟩
  simpa only [b.1,zero_smul,smul_zero,add_zero] using a.hasFDerivAt.fun_mul b.2

theorem sub (a : Vanish x f) (b : Vanish x g) : Vanish x (fun y => f y - g y) := by
  exact ⟨by dsimp only; rw [a.1,b.1,sub_zero],by simpa only [sub_zero] using a.2.fun_sub b.2⟩

theorem sum {F : Index → Point → ℝ} (a : ∀ i, Vanish x (F i)) :
    Vanish x (fun y => ∑ i, F i y) := by
  refine ⟨Finset.sum_eq_zero fun i _ => (a i).1,?_⟩
  simpa only [Finset.sum_const_zero] using HasFDerivAt.fun_sum (u := Finset.univ)
    (A' := fun _ => 0) (fun i _ => (a i).2)

theorem remainder (B : ℝ) (d : good x) :
    Vanish x (error B (connection x) (gauge x)) := by
  have m (i j : Index) : DifferentiableAt ℝ (fun y => metricDensity y i j) x :=
    ((entry i j).contDiff.contDiffAt.comp _ (TorusJetSmooth.metric d)).differentiableAt (by simp)
  have c (i j k : Index) : DifferentiableAt ℝ
      (fun y => connection y i j k - connection x i j k) x :=
    (((entry j k).contDiff.contDiffAt.comp _ (contDiffAt_pi.mp
      (TorusJetSmooth.christoffel d) i)).differentiableAt (by simp)).sub_const _
  have v (i : Index) : DifferentiableAt ℝ (fun y => gauge y i - gauge x i) x :=
    ((contDiffAt_pi.mp (TorusJetSmooth.vector d) i).differentiableAt (by simp)).sub_const _
  unfold error
  refine weight (differentiableAt_const _) (sub ?_ ?_)
  · simp only [quad,first,second,pair,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,
      Pi.sub_apply,Matrix.sub_apply,Finset.mul_sum]
    refine sub ?_ ?_
    · exact sum fun i => sum fun j => sum fun k => sum fun a =>
        weight (m i j) (product (c i k a) (c j a k) (sub_self _) (sub_self _))
    · exact sum fun i => sum fun j => sum fun k => sum fun a =>
        weight (m i j) (product (c i k j) (c k a a) (sub_self _) (sub_self _))
  · simp only [dotProduct,Matrix.mulVec,Pi.sub_apply,Finset.mul_sum,div_eq_inv_mul]
    refine sum fun i => sum fun j => weight (differentiableAt_const _) ?_
    exact product (v i) ((m i j).mul (v j)) (sub_self _) (by simp)

theorem derivative (B : ℝ) (d : good x) :
    fderiv ℝ (integrand B TorusTetrad.localFrame) x =
      fderiv ℝ (frozen B (connection x) (gauge x)) x := by
  have m := (TorusSmoothDensity.density B (TorusTetrad.regular d).2).differentiableAt
    (x := x) (by simp)
  have l := m.hasFDerivAt.fun_sub (remainder B d).2
  rw [sub_zero] at l
  symm
  apply HasFDerivAt.fderiv
  apply l.congr_of_eventuallyEq
  filter_upwards [openGood d] with y hy
  exact (eq_sub_iff_add_eq.mpr (split B hy (TorusConnection.torsion _ (sym x)) _).symm)

end Gravity.TorusEnvelope
