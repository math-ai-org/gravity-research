module
public import Gravity.ClockLegendreDomain
public import Gravity.ClockConfiguration

/-! Scale the velocities in the Legendre transform. At each admissible
point the resulting equation is the original canonical defect times t. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
variable {H G : B → X → ℝ} {W : Set (B × X)} {b : Patch → B}

def scaled (H : B → X → ℝ) (p : ℝ × B × X) :=
  lag H (p.2.1,p.1 • p.2.2)

def stretch (t : ℝ) : (B × X) →L[ℝ] (B × X) :=
  (ContinuousLinearMap.fst ℝ B X).prod (t • ContinuousLinearMap.snd ℝ B X)

theorem stretchDerivative {t : ℝ} {x : B × X}
    (d : DifferentiableAt ℝ (lag H) (x.1,t • x.2)) (u : B × X) :
    dx (scaled H) u (t,x) = fderiv ℝ (lag H) (x.1,t • x.2) (u.1,t • u.2) := by
  have g : DifferentiableAt ℝ (scaled H) (t,x) :=
    d.comp (f := fun p : ℝ × B × X => (p.2.1,p.1 • p.2.2)) (t,x) (by fun_prop)
  have a := g.hasFDerivAt.comp (f := fun y : B × X => (t,y)) x
    ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id (𝕜 := ℝ) x))
  have c := d.hasFDerivAt.comp (f := stretch (B := B) t) x (stretch (B := B) t).hasFDerivAt
  exact congrArg (fun l : (B × X) →L[ℝ] ℝ => l u) (a.unique c)

theorem scaleIdentity {t : ℝ} {z : B} {x : X}
    (a : admissibleAt H W (z,t • x)) (u : B) (R : X) :
    law (scaled H) (z,x) (u,0) (0,R) t =
      t * (fderiv ℝ (Function.uncurry H) (recoverMap H (z,t • x)) (-(t • u),0) -
        ∑ i, inverse (H z) (t • x) i * R i) := by
  obtain ⟨_,_,_,d,e⟩ := a
  rw [law,stretchDerivative d,stretchDerivative d,e,e]
  have eq : (-(t • u), (0:X)) = -(t • (u,(0:X))) := by apply Prod.ext <;> simp
  simp only [Pi.zero_apply,mul_zero,Finset.sum_const_zero,
    show ((0,0) : B × X) = 0 from rfl,map_zero,Pi.smul_apply,smul_eq_mul,eq,map_neg,map_smul]
  have s : (∑ i, inverse (H z) (t • x) i * (t * R i)) =
      t * ∑ i, inverse (H z) (t • x) i * R i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [s]
  ring

variable [FiniteDimensional ℝ B]

theorem smoothScaled {z : B} (a : Regular H z) (x : X) :
    ContDiffAt ℝ ∞ (scaled H) (0,z,x) := by
  have d : ContDiffAt ℝ ∞ (lag H) (z,(0:ℝ) • x) := by
    rw [zero_smul]
    exact smoothLagrangian a
  exact d.comp (f := fun p : ℝ × B × X => (p.2.1,p.1 • p.2.2)) (0,z,x) (by fun_prop)

end Gravity.ClockRecursion
