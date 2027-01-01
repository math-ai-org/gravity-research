module
public import Gravity.ClockEinsteinResidual

/-! Trace the scalar Hessian using the same connection as the Ricci
tensor. The mixed Hessian does not contribute in the normal frame. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion.Space
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff Matrix Matrix.Norms.Operator
open Potential
open Jet (smooth Triple Quad)
open Gravity.ClockRecursion.Potential.Normal (Γ ricci compatible gammaSym)

namespace Observer
variable (z : Observer) (s : compatible z.site) (p : z.q.PosDef)

open Gravity.ClockRecursion.Potential.Normal (outer Hess)
variable {N : Patch → ℝ} {x : Patch}

def wave :=
  -(z.bend 6 - ∑ a, z.omega none none a * z.gradient a) +
    ∑ i, ∑ j, z.A i j *
      (z.site.2.2.2 j i - ∑ a, z.omega (some j) (some i) a * z.gradient a)

structure Lapse (z : Observer) (N : Patch → ℝ) (x : Patch) : Prop where
  pos : 0 < N x
  gradient : ∀ i, partialD i N x = N x * z.accel i
  hessian : ∀ i j, partialD j (partialD i N) x =
    N x * (z.da j i + z.accel j * z.accel i)

variable {z}
namespace Lapse
variable (n : Lapse z N x)
include n

theorem hessEq (i j : I) :
    hess z.site N x i j = N x * z.accelerationD i j := by
  simp only [hess,accelerationD,n.hessian,n.gradient,mul_sub,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem tiltEq :
    tilt z.site N x = N x * (∑ a, z.omega none none a * z.gradient a) := by
  simp only [tilt,Fintype.sum_option,z.zero,zero_mul,zero_add,z.acceleration,
    Observer.gradient,n.gradient,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change z.A i j * _ * _ = _
  ring
end Lapse

include s
theorem waveEq (n : Lapse z N x) :
    drive z.site N x - N x * (z.bend 6 + z.W.trace * z.velocity 6) = N x * z.wave := by
  have r (i j : I) :
      z.site.2.2.2 j i - (∑ a, z.omega (some j) (some i) a * z.gradient a) =
      Hess z.site i j - z.K i j * z.velocity 6 := by
    simp only [Fintype.sum_option,z.extrinsic,z.intrinsic s,gradient,Hess,gammaSym s _ j i,z.kSym j i]
    ring
  rw [drive,n.tiltEq,wave]
  have v : (∑ i, ∑ j, z.A i j * (z.K i j * z.velocity 6)) = z.W.trace * z.velocity 6 := by
    change _ = (shape z.site.1 z.velocity).trace * _
    rw [shapeTrace]
    simp only [tr,Finset.sum_mul,mul_assoc]
    rfl
  simp only [r,mul_sub,Finset.sum_sub_distrib,v]
  change N x * laplace z.site + N x * _ - _ = N x * (-_ + (laplace z.site - _))
  ring

end Observer
end Gravity.ClockRecursion.Space
