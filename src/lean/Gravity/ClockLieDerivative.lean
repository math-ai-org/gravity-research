module
public import Gravity.ClockLieLaw
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Differentiate the Lie-Poisson tensor. Both Hessian terms and the
derivative of the linear tensor enter the infinitesimal identity. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockLie
open SpinRows SpinWave SpinFourier ClockSymbol SpinSymbol ClockBoson
open Set Filter Topology
open scoped ComplexConjugate ComplexInnerProductSpace
variable {ι τ : Type} [Fintype ι] [Fintype τ] {c : ι → ι → ι → ℝ}

def val (f : Test ι) (x : Space ι) := (f x).re

def d (f : Test ι) := fderiv ℝ (val f)

def tensor (c : ι → ι → ι → ℝ) (x : Space ι) (p : Space ι →L[ℝ] ℝ) :=
  point fun i => p (dir c i x)

theorem regular (f : Test ι) : ContDiff ℝ 2 (val f) :=
  Complex.reCLM.contDiff.comp (f.smooth _)

theorem dApply (f : Test ι) (x v : Space ι) : d f x v = (fderiv ℝ f x v).re := by
  have e := Complex.reCLM.hasFDerivAt.comp x (f.hasFDerivAt x)
  exact DFunLike.congr_fun e.fderiv v

theorem second (f : Test ι) (x : Space ι) : DifferentiableAt ℝ (d f) x :=
  ((regular f).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x

theorem velo (f : Test ι) (x : Space ι) (i : ι) :
    velocity c f x i = d f x (dir c i x) := by
  rw [dApply]
  rfl

theorem dv (f : Test ι) (x v : Space ι) (i : ι) :
    fderiv ℝ (velocity c f) x v i =
      d f x (dir c i v) + fderiv ℝ (d f) x v (dir c i x) := by
  have l := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x
    (((ClockDecode.smooth f c).differentiable one_ne_zero x).hasFDerivAt)
  have r := (second f x).hasFDerivAt.clm_apply (dir c i).hasFDerivAt
  have e : EuclideanSpace.proj (𝕜 := ℝ) i ∘ velocity c f =
      fun y => d f y (dir c i y) := funext fun _ => velo _ _ _
  rw [e] at l
  exact DFunLike.congr_fun (l.unique r) v

theorem symm (f : Test ι) (x v w : Space ι) :
    fderiv ℝ (d f) x v w = fderiv ℝ (d f) x w v :=
  ((regular f).contDiffAt.isSymmSndFDerivAt (by norm_num)).eq v w

variable {x : Space ι}

theorem preserves (r : Relations c x) (f : Test ι) (k : ι) :
    fderiv ℝ (velocity c f) x (dir c k x) - dir c k (velocity c f x) =
      tensor c x ((EuclideanSpace.proj k).comp (fderiv ℝ (velocity c f) x)) := by
  apply PiLp.ext
  intro j
  change fderiv ℝ (velocity c f) x (dir c k x) j - dir c k (velocity c f x) j =
    fderiv ℝ (velocity c f) x (dir c j x) k
  rw [dv,dv,symm f x (dir c k x)]
  have h := congrArg (d f x) (r.jacobi j k)
  simp only [map_sub,map_sum,map_smul,smul_eq_mul] at h
  rw [dirApply]
  simp only [velo]
  linarith

variable [DecidableEq ι]

theorem expand (p : Space ι →L[ℝ] ℝ) (x : Space ι) :
    p x = ∑ i, p (axis i) * x i := by
  conv_lhs => rw [expansion x]
  simp only [map_sum,map_smul,smul_eq_mul,mul_comm]

theorem skew (r : Relations c x) (p q : Space ι →L[ℝ] ℝ) :
    p (tensor c x q) = -q (tensor c x p) := by
  rw [expand p,expand q]
  change ∑ i, p (axis i) * q (dir c i x) = -∑ j, q (axis j) * p (dir c j x)
  conv_lhs =>
    arg 2; ext i; rw [expand q, Finset.mul_sum]
  conv_rhs =>
    arg 1; arg 2; ext j; rw [expand p, Finset.mul_sum]
  rw [Finset.sum_comm,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [r.skew j i]; ring

theorem lie (r : Relations c x) (f g : Test ι) (real : ∀ y, conj (f y) = f y) :
    velocity c (principal c f g) x =
      fderiv ℝ (velocity c g) x (velocity c f x) -
      fderiv ℝ (velocity c f) x (velocity c g x) := by
  have e : val (principal c f g) = fun y => d g y (velocity c f y) := by
    funext y
    rw [val,principalApply _ f real,dApply]
  have h := (second g x).hasFDerivAt.clm_apply
    ((ClockDecode.smooth f c).differentiable one_ne_zero x).hasFDerivAt
  rw [← e] at h
  apply PiLp.ext
  intro k
  have z := congrArg (d g x) (preserves r f k)
  rw [map_sub,skew r] at z
  have q : tensor c x (d g x) = velocity c g x := PiLp.ext fun i => (velo g x i).symm
  rw [q,ContinuousLinearMap.comp_apply] at z
  change _ - _ = -(fderiv ℝ (velocity c f) x (velocity c g x) k) at z
  rw [PiLp.sub_apply,velo,d,h.fderiv,dv]
  change d g x (fderiv ℝ (velocity c f) x (dir c k x)) +
    fderiv ℝ (d g) x (dir c k x) (velocity c f x) = _
  rw [symm g]
  linarith

end Gravity.ClockLie
