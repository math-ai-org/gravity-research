module
public import Gravity.ClockReadingPreservation

/-! Express the momentum equation in the density coordinates used by
the Legendre inversion. The connection trace cancels for a weight-one
symmetric contravariant tensor density. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff
open Jet (smooth adjoint partialGrad partialHess evaluate Triple Second)

namespace Reading
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {H : B → X → ℝ} {J : Prolongation B} {O : Set Patch}
  {N M : Patch → ℝ} {P Q R : Patch → X} {x : Patch}
open Potential (Site metric)
variable {π : B →L[ℝ] Site}
variable {z : State B} {g : Curve B}
open scoped Matrix
open Potential (density volumeAt upper At)
variable {F : Potential.Normal.Polynomial} {Ω : Set B}

def divDensity (p : Site) (P : Patch → X) (x : Patch) (j : I) :=
  (∑ i, partialD i (fun y => density (P y) j i) x) +
    (∑ i, ∑ k, Potential.Normal.Γ p j i k * density (P x) i k)

def admMomentum (p : Site) (P : Patch → X) (x : Patch) (i : I) :=
  -2 * (∑ j, metric p.1 i j * divDensity p P x j) + P x 6 * p.2.1.2 i

theorem tensorDerivative (s : ContDiff ℝ ∞ P) (i j : I) :
    partialD i (A P j i) x = 2 * partialD i (fun y => density (P y) j i) x := by
  have t : DifferentiableAt ℝ (fun y => density (P y) j i) x :=
    ((contDiff_pi.mp s (slot j i)).div_const (if j = i then 2 else 4)).differentiable (by simp) x
  unfold A partialD
  rw [(t.hasFDerivAt.const_mul 2).fderiv]
  simp

theorem lowerSlope {p : Site} (a : (metric p.1).PosDef) (i : I) :
    ∑ j, metric p.1 i j * Potential.raisedGrad p j = p.2.1.2 i := by
  have e : (metric p.1) *ᵥ ((metric p.1)⁻¹ *ᵥ p.2.1.2) = p.2.1.2 := by
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr a.det_pos.ne'),
      Matrix.one_mulVec]
  exact congrFun e i

theorem identifyMomentum (p : physical π J O z) (hx : x ∈ O) (i : I) :
    z.momentumDensity π x i = admMomentum (π (z.data x)) z.P x i := by
  have t := (p.2 x hx).2
  rw [State.momentumDensity,admMomentum,← lowerSlope (p := π (z.data x)) t.pos i]
  simp only [current,tensorDerivative z.smooth,t.connection,t.slope,Function.comp_apply,
    divDensity,Potential.Normal.Γ,A,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e (u v : ℝ) : u * (2*v) = 2 * (u*v) := by ring
  simp only [e,← Finset.mul_sum,Finset.sum_add_distrib]
  ring

end Reading
end Gravity.ClockRecursion
