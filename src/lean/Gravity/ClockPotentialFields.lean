module
public import Gravity.ClockPotentialPrincipal

/-! The order-two rest density. A field vector consists of half the
metric and the scalar. The site stores its first and second derivatives. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff
open Jet (smooth adjoint partialGrad partialHess evaluate Triple Second)

namespace Potential
open Jet (Spatial firstJet secondJet hessianJet gradientJet)

abbrev Site := X × Spatial

def tensor (u : X) : Matrix3 := fun i j => u (slot i j)
def metric (u : X) : Matrix I I ℝ := Matrix.of fun i j => 2 * tensor u i j
def upper (u : X) : Matrix3 := fun i j => (metric u)⁻¹ i j
def volumeAt (u : X) := Real.sqrt (metric u).det

theorem symmetric (u : X) : sym (tensor u) := by
  intro i j
  rw [tensor,tensor,swap]

theorem upperSym (u : X) : sym (upper u) := by
  have h : (metric u).transpose = metric u := by
    ext i j
    simp [metric,symmetric u j i]
  have eq : ((metric u)⁻¹).transpose = (metric u)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv,h]
  intro i j
  exact congrArg (fun M : Matrix I I ℝ => M j i) eq

structure Coefficients where
  b : ℝ → ℝ
  c : ℝ → ℝ
  e : ℝ → ℝ
  U : ℝ → ℝ
  curvature : ContDiff ℝ ∞ b
  gradient : ContDiff ℝ ∞ c
  laplace : ContDiff ℝ ∞ e
  potential : ContDiff ℝ ∞ U

namespace Coefficients
variable (C : Coefficients)

def energy (p : Site) :=
  volumeAt p.1 * (-Jet.potential (C.b (p.1 6)) (C.c (p.1 6))
    (C.e (p.1 6)) (upper p.1) p.2 - C.U (p.1 6))

def principalAt (p : Site) (u : X) :=
  principal (C.b (p.1 6)) (C.e (p.1 6)) (upper p.1) (tensor u) (u 6)

def second (p : Site) (u : X) (i j : I) :=
  volumeAt p.1 * C.principalAt p u i j

def first (p : Site) (u : X) (i : I) :=
  fderiv ℝ C.energy p (0,firstJet (tensor u) (u 6) (gradientJet i),0)

theorem secondSym (p : Site) (u : X) : sym (C.second p u) := by
  intro i j
  exact congrArg (volumeAt p.1 * ·)
    (principalSym _ _ _ _ _ (upperSym p.1) (symmetric u) i j)

theorem spatialDerivative {p : Site} (d : DifferentiableAt ℝ C.energy p) (w : Spatial) :
    fderiv ℝ C.energy p (0,w) =
      -volumeAt p.1 * Jet.dPotential (C.b (p.1 6)) (C.c (p.1 6)) (C.e (p.1 6))
        (upper p.1) p.2 (0,w) := by
  let F := Jet.potential (C.b (p.1 6)) (C.c (p.1 6)) (C.e (p.1 6)) (upper p.1)
  have h : DifferentiableAt ℝ (fun t : ℝ => F (p.2 + t • w)) 0 :=
    ((Jet.smoothPotential _ _ _).differentiable (by simp) _).comp
      (f := fun t : ℝ => (upper p.1,p.2 + t • w)) 0 (by fun_prop)
  rw [← d.lineDeriv_eq_fderiv,Jet.direction]
  change deriv (fun t : ℝ => C.energy (p+t • ((0,w) : Site))) 0 =
    -volumeAt p.1 * deriv (fun t : ℝ => F (p.2+t • w)) 0
  simp only [energy,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_zero,add_zero]
  change deriv (fun t : ℝ => volumeAt p.1 * (-F (p.2 + t • w) - C.U (p.1 6))) 0 = _
  simpa only [Pi.neg_apply,mul_neg,neg_mul] using!
    ((h.hasDerivAt.neg.sub_const (C.U (p.1 6))).const_mul (volumeAt p.1)).deriv

theorem secondDerivative {p : Site} (d : DifferentiableAt ℝ C.energy p)
    (u : X) (i j : I) :
    fderiv ℝ C.energy p (0,0,secondJet (tensor u) (u 6) (hessianJet i j)) =
      C.second p u i j := by
  rw [C.spatialDerivative d,Jet.highest,second,principalAt,
    ← principalComponent _ _ _ _ _ (upperSym p.1) (symmetric u)]
  ring

end Coefficients
end Potential
end Gravity.ClockRecursion
