module
public import Gravity.ClockImplicit
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Plane-dependent analytic constraint data for q = exp(2a) δ.
The seventh component of Y is the densitized scalar momentum. The other
six are the orthonormal momentum components multiplied by exp(3a). -/
noncomputable section
@[expose] public section
namespace Gravity.ClockKinetic
open MeasureTheory Filter Topology Set
open scoped ContDiff
namespace Plane

def norm2 (w : I → ℝ) := ∑ i, w i ^ 2
def contract (w : I → ℝ) (x : X) (i : I) := ∑ j, w j * x (slot i j)

def potential (b c e ν : ℝ) (a φ : ℝ → ℝ) (t : ℝ) :=
  ν * Real.exp (-2 * a t) *
    (b*(4*deriv (deriv a) t + 2*(deriv a t)^2) -
     e*(deriv (deriv φ) t + deriv a t * deriv φ t) - c*(deriv φ t)^2)

def physical (a : ℝ → ℝ) (Y : ℝ → X) (t : ℝ) := Real.exp (-3*a t) • Y t

def constraints (f : X → ℝ) (b c e U : ℝ) (w : I → ℝ) (a φ : ℝ → ℝ)
    (Y : ℝ → X) (t : ℝ) :=
  f (physical a Y t) + U + potential b c e (norm2 w) a φ t = 0 ∧
  ∀ i, contract w (deriv Y t) i =
    (deriv a t * trP (Y t) + Y t 6 * deriv φ t / 2) * w i

def cubic (g A B t : ℝ) := g*t + A/2*t^2 + B/6*t^3

theorem cubicD (g A B t : ℝ) : deriv (cubic g A B) t = g + A*t + B/2*t^2 := by
  have h := hasDerivAt_id' t
  exact (show HasDerivAt (cubic g A B) (g + A*t + B/2*t^2) t by
    convert ((h.const_mul g).add ((h.fun_pow 2).const_mul (A/2))).add
      ((h.fun_pow 3).const_mul (B/6)) using 1
    · rfl
    norm_num
    ring).deriv

theorem cubicDD (g A B t : ℝ) : deriv (deriv (cubic g A B)) t = A + B*t := by
  rw [show deriv (cubic g A B) = _ from funext (cubicD g A B)]
  have h := hasDerivAt_id' t
  convert (((h.const_mul A).const_add g).add ((h.fun_pow 2).const_mul (B/2))).deriv using 1
  norm_num
  ring

theorem cubicA (g A B t : ℝ) : AnalyticAt ℝ (cubic g A B) t := by
  unfold cubic
  fun_prop

theorem potentialD (b c e ν g A B C D : ℝ) :
    HasDerivAt (potential b c e ν (cubic 0 A C) (cubic g B D))
      (ν*(4*b*C - e*(D+A*g) - 2*c*g*B)) 0 := by
  have t := hasDerivAt_id' (0:ℝ)
  have dd (r x y : ℝ) : HasDerivAt (deriv (cubic r x y)) x 0 :=
    by simpa [cubicDD] using
      (show DifferentiableAt ℝ (deriv (cubic r x y)) 0 by
        simp only [funext (cubicD r x y)]
        fun_prop).hasDerivAt
  have d3 (r x y : ℝ) : HasDerivAt (deriv (deriv (cubic r x y))) y 0 := by
    rw [funext (cubicDD r x y)]
    simpa using (t.const_mul y).const_add x
  have da : HasDerivAt (cubic 0 A C) 0 0 :=
    by simpa [cubicD] using (cubicA 0 A C 0).differentiableAt.hasDerivAt
  have u := dd 0 A C
  have v := dd g B D
  have res := ((da.const_mul (-2)).exp.const_mul ν).mul
    (((((d3 0 A C).const_mul 4).add ((u.fun_pow 2).const_mul 2)).const_mul b).sub
      (((d3 g B D).add (u.mul v)).const_mul e) |>.sub ((v.fun_pow 2).const_mul c))
  convert res using 1
  · rfl
  simp [cubicDD, cubicD, cubic]
  ring_nf
  simp

theorem potentialMatch {b e ν : ℝ} (used : b ≠ 0 ∨ e ≠ 0) (n : ν ≠ 0) (c g v d : ℝ) :
    ∃ A B C D, let p := potential b c e ν (cubic 0 A C) (cubic g B D)
               p 0 = v ∧ HasDerivAt p d 0 := by
  have sol (r : ℝ) : ∃ x y, ν*(4*b*x-e*y) = r := by
    rcases used with h|h
    · exact ⟨r/(4*b*ν),0,by field_simp; ring⟩
    · exact ⟨0,-r/(e*ν),by field_simp; ring⟩
  obtain ⟨A,B,t⟩ := sol (v + ν*c*g^2)
  obtain ⟨C,D,u⟩ := sol (d + ν*(e*A*g+2*c*g*B))
  refine ⟨A,B,C,D,?_,?_⟩
  · simp [potential, cubicDD, cubicD, cubic]
    linarith
  · convert potentialD b c e ν g A B C D using 1
    linarith

end Plane
end Gravity.ClockKinetic
