module
public import Gravity.ClockNormalPermutations

/-! On a normal frame, the most general polynomial of total derivative
order at most two has a constant, a term linear in dφ, a term quadratic
in dφ, and terms linear in the second derivatives. The coefficients
are arbitrary smooth functions of the undifferentiated scalar. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff
open Jet (smooth adjoint partialGrad partialHess evaluate Triple Second)

namespace Potential
open Jet (Spatial firstJet secondJet hessianJet gradientJet)
namespace Normal
open Jet (Triple Quad)
variable {u : X} {p : Site}

structure Polynomial where
  Z : ℝ → ℝ
  L : ℝ → Terms →L[ℝ] ℝ
  smoothZ : ContDiff ℝ ∞ Z
  smoothL : ∀ T, ContDiff ℝ ∞ (fun φ => L φ T)

namespace Polynomial
variable (F : Polynomial)

/-- The value per unit volume is the same in normal coordinates
related by a cubic coordinate change and a signed permutation. -/
def covariantAt (p : Site) (y : ℝ) :=
  ∀ (r : Basis p.1) (S : Quad), cubic S →
    ∀ σ : I → I, Function.Bijective σ → ∀ ε : I → ℝ, (∀ i, ε i ^ 2 = 1) →
      F.Z (p.1 6) + F.L (p.1 6) (axes (adjust (frame (p := p) r) S) σ ε) = y

def coefficients : Coefficients where
  b φ := F.L φ rTerm / 6
  c φ := F.L φ gTerm / 3
  e φ := F.L φ hTerm / 3
  U φ := -F.Z φ
  curvature := (F.smoothL _).div_const _
  gradient := (F.smoothL _).div_const _
  laplace := (F.smoothL _).div_const _
  potential := F.smoothZ.neg

theorem averaged {y : ℝ} (a : compatible p) (h : F.covariantAt p y) (r : Basis p.1) :
    F.L (p.1 6) (sum6 (keep (frame (p := p) r))) = 6 * (y - F.Z (p.1 6)) := by
  apply invariantSum
  intro σ b
  have d (k : I) (i : I) : flip k i ^ 2 = 1 := by unfold flip; split <;> norm_num
  have t := h r _ (symmetricCorrection (frame (p := p) r).2.2.2) σ b
  have e := congrArg (F.L (p.1 6)) (projection σ (T := frame (p := p) r) (fourSym a r))
  simp only [map_add,map_smul,smul_eq_mul] at e
  linarith only [e,t 1 (by simp),t _ (d 0),t _ (d 1),t _ (d 2)]

theorem classified {y : ℝ} (a : compatible p) (h : F.covariantAt p y)
    (pos : (metric p.1).PosDef) :
    y = F.coefficients.b (p.1 6) * tr (upper p.1) (ricci p) +
      F.coefficients.e (p.1 6) * tr (upper p.1) (Hess p) +
      F.coefficients.c (p.1 6) * tr (upper p.1) (outer p.2.1.2) - F.coefficients.U (p.1 6) := by
  obtain ⟨r⟩ := existsBasis pos
  have e := F.averaged a h r
  rw [projectedSum] at e
  simp only [map_add,map_smul,smul_eq_mul,frame,scalarCurvature a,r.square,r.diagonal] at e
  simp only [coefficients]
  linear_combination -e / 6

end Polynomial

end Normal
end Potential
end Gravity.ClockRecursion
