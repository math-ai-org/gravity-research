module
public import Gravity.ClockEinsteinStress

/-! Off shell the second Hamilton equation pairs with precisely the
spatial metric residual and the scalar wave residual. No constraint
or gravitational equation is used in this identity. -/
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

variable {z} {B U : ℝ} {P D : X}
variable (b : 0 < B) (u : NormalPath z B P D) (n : Lapse z N x)

include p b u in
theorem kineticForce (w : X) :
    geoRate B z.site.1 P w = 4 * B * (rev z.W * z.W * shape z.site.1 w).trace -
      (shape z.site.1 w).trace * (B * ((z.W*z.W).trace - z.W.trace^2)) := by
  obtain ⟨m,r,g,_⟩ := legendreFlow p b u
  have c : z.W * rev z.W = rev z.W * z.W := by
    simp only [rev,mul_sub,sub_mul,Matrix.mul_smul,Matrix.smul_mul,mul_one,one_mul]
  rw [geoRate,r,g,m,Matrix.mul_smul,c,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul]
  ring

include s p b u n
set_option maxHeartbeats 1200000 in
theorem metricTest (U : ℝ) (w : X) :
    N x * (2 * (volumeAt z.site.1 * B) * (z.tensor * shape z.site.1 w).trace) +
      stress B U z.site P N x w =
      N x * volumeAt z.site.1 * z.test B U w := by
  have l := (legendreFlow p b u).2.2.2
  rw [stress,kineticForce p b u,sourceRate,l,forceValue n,z.testValue s p,z.stressTrace]
  unfold pair
  ring

theorem identity (U : ℝ) (w : X) :
    N x * pairing z.shift P D w + reaction B U z.site P N x w =
      N x * volumeAt z.site.1 * (z.test B U w - z.wave * w 6) := by
  rw [NormalPath.rate p u,reaction]
  linear_combination metricTest s p b u n U w - volumeAt z.site.1 * w 6 * waveEq s n

theorem separate (e : ∀ w, N x * pairing z.shift P D w + reaction B U z.site P N x w = 0) :
    z.wave = 0 ∧ ∀ w, z.test B U w = 0 := by
  have v := mul_pos n.pos (volPos (p := z.site) p)
  have r (w) := (mul_eq_zero.mp ((identity s p b u n U w).symm.trans (e w))).resolve_left v.ne'
  have k : curvature (axis 6) = 0 := by
    ext i j
    exact congrFun (congrFun pureScalar i) j
  have t : z.wave = 0 := by
    have j : axis 6 6 = 1 := by simp [axis]
    simpa [test,shape,k,j] using r (axis 6)
  exact ⟨t,fun w => by simpa [t] using r w⟩

end Observer
end Gravity.ClockRecursion.Space
