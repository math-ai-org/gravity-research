module
public import Gravity.ClockCurvedEuler

/-! For fixed tensor k and scalar v, the configuration changes by
(2ηk, ηv). P, s, the inverse metric and the volume depend on the value
of η. The derivatives of η enter only through the two spatial jets. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockKinetic.Jet
open MeasureTheory Filter Topology Set
open scoped ContDiff

namespace Background
variable (p : Background)
variable (b c e : ℝ) (k : Matrix3) (v : ℝ)

structure Fiber where
  atValue : ℝ × Patch → ℝ × ℝ × Matrix3
  regular : ∀ x, ContDiffAt ℝ 1 atValue (0,x)
  radius : ∀ x, (atValue (0,x)).1 = p.r x
  inverse : ∀ x, (atValue (0,x)).2.2 = p.A x

variable {p} (a : Fiber p)

def integrand (x : Patch) (y : ℝ × Spatial) :=
  let l := a.atValue (y.1,x)
  l.1 * (l.2.1 + potential b c e l.2.2 (p.w x + y.2))

theorem diffIntegrand (x : Patch) :
    DifferentiableAt ℝ (integrand b c e a x) 0 := by
  have s : DifferentiableAt ℝ (fun y : ℝ × Spatial => a.atValue (y.1,x)) 0 :=
    ((a.regular x).differentiableAt one_ne_zero).comp 0
      (differentiableAt_fst.prodMk (differentiableAt_const _))
  exact s.fst.mul (s.snd.fst.add (((smoothPotential b c e).differentiable
    (by simp) _).comp _ (s.snd.snd.prodMk ((differentiableAt_const _).add differentiableAt_snd))))

def zeroth (x : Patch) := deriv (fun t => integrand b c e a x (t,0)) 0

theorem directional (x : Patch) (h : ℝ × Spatial) :
    deriv (fun t : ℝ => integrand b c e a x (t • h)) 0 =
      fderiv ℝ (integrand b c e a x) 0 h := by
  simpa [lineDeriv] using (diffIntegrand b c e a x).lineDeriv_eq_fderiv (v := h)

set_option maxHeartbeats 600000 in
theorem derivative (x : Patch) (s : ℝ) (w : Spatial) :
    HasDerivAt (fun t : ℝ => integrand b c e a x (t • (s,w)))
      (zeroth b c e a x * s + p.r x * dPotential b c e (p.A x) (p.w x) (0,w)) 0 := by
  let D := fderiv ℝ (integrand b c e a x) 0
  have h : HasDerivAt (fun t : ℝ => integrand b c e a x (t • (s,w))) (D (s,w)) 0 := by
    simpa [HasLineDerivAt,D] using (diffIntegrand b c e a x).hasFDerivAt.hasLineDerivAt (s,w)
  have a0 : D (1,0) = zeroth b c e a x := by
    unfold D
    rw [← directional]
    simp [zeroth]
  have dw : D (0,w) = p.r x * dPotential b c e (p.A x) (p.w x) (0,w) := by
    have d : DifferentiableAt ℝ (fun t : ℝ => potential b c e (p.A x) (p.w x + t • w)) 0 :=
      ((smoothPotential b c e).differentiable (by simp) _).comp
        (f := fun t : ℝ => (p.A x, p.w x + t • w)) 0 (by fun_prop)
    unfold D
    rw [← directional,direction]
    simp only [integrand,Prod.smul_fst,Prod.smul_snd,smul_zero,a.radius,a.inverse]
    rw [deriv_const_mul _ (d.const_add _),deriv_const_add]
  have decomp : (s,w) = s • ((1,0) : ℝ × Spatial) + (0,w) := by apply Prod.ext <;> simp
  have r : D (s,w) = _ := congrArg D decomp
  rw [map_add,map_smul,a0,dw,smul_eq_mul,mul_comm s] at r
  rwa [← r]

end Background
end Gravity.ClockKinetic.Jet
