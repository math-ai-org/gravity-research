module
public import Gravity.ClockReadingDilation

/-! The local momentum constraint in raised density components. -/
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

def A (P : Patch → X) (i j : I) (x : Patch) := 2 * Potential.density (P x) i j
def lower (g : Geometry) (P : Patch → X) (i : I) (x : Patch) :=
  (∑ a, ∑ b, g.Γ x i a b * A P a b x) - g.u x i * P x 6

def current (g : Geometry) (P : Patch → X) (x : Patch) (k : I) :=
  -(∑ i, partialD i (A P k i) x) -
    (∑ i, ∑ j, g.Γ x k i j * A P i j x) + P x 6 * g.u x k

def linear (z : X × X) := ∑ i, z.1 i * z.2 i

theorem linearRate (u v : X) :
    fderiv ℝ linear (u,0) (0,v) = ∑ i, u i * v i := by
  have a : DifferentiableAt ℝ linear (u,0) := by
    unfold linear
    fun_prop
  rw [← a.lineDeriv_eq_fderiv,lineDeriv]
  have e (t : ℝ) : linear ((u,0) + t • ((0,v) : X × X)) = t * ∑ i, u i * v i := by
    simp [linear,Finset.mul_sum,mul_left_comm]
  simp_rw [e]
  simp

theorem fluxEq : Geometry.flux linear P 0 = A P := by
  funext i j x
  simp only [Geometry.flux,Geometry.tensor,Pi.zero_apply,linearRate,A,Potential.density,
    Matrix.of_apply,axis,Pi.single_apply,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  split <;> ring

theorem lowerEq (g : Geometry) : g.drift linear P 0 = lower g P := by
  funext i x
  have e (a b) := congrFun (congrFun (congrFun (fluxEq (P := P)) a) b) x
  simp only [Geometry.flux,Pi.zero_apply] at e
  simp [Geometry.drift,Geometry.lower,e,Geometry.matter,linearRate,lower,axis,Pi.single_apply,mul_ite]

variable (g : Geometry) (p : ContDiff ℝ ∞ P)
include p

theorem regularA (i j : I) : ContDiff ℝ 1 (A P i j) :=
  contDiff_const.mul (((contDiff_pi.mp p (slot i j)).of_le (by simp)).div_const _)

theorem regularLower (i : I) : Continuous (lower g P i) := by
  refine Continuous.sub (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => ?_)
    ((contDiff_pi.mp g.smooth i).continuous.mul (contDiff_pi.mp p 6).continuous)
  exact (contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp g.regular i) a) b).continuous.mul
    (regularA p a b).continuous

theorem shiftBracket (n : test O N) (m : test O M) :
    shiftValue P (g.shift N M) = bracket (A P) (lower g P) N M := by
  rw [← fluxEq,← lowerEq,← g.weakShift linear n m
    (by rw [fluxEq];exact regularA p) (by rw [lowerEq];exact regularLower g p)]
  simp only [testShift,Pi.zero_apply,linearRate,shiftValue]

namespace Chart
theorem momentumConstraint {c : Chart B} (d : c.Reads J H O) (hx : x ∈ O)
    (h : P x ∈ c.fiber x) (m : c.momentumReading J H P O) :
    current (c.g 0) P x = 0 := by
  obtain ⟨V,v,i,e⟩ := shiftZero d hx p h m
  funext k
  have t := divergence_zero (regularA p) (regularLower (c.g 0) p) v
    (fun N M n l => (shiftBracket (c.g 0) p n l).symm.trans (e N M n l)) i k
  simp only [current,Pi.zero_apply]
  unfold ClockKinetic.divergence lower at t
  linarith

end Chart

end Reading
end Gravity.ClockRecursion
