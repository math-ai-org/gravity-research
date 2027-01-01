module
public import Gravity.ClockEinsteinPath

/-! Time derivative of the two Legendre identities. The input path
is defined only near the event and need not solve the field equations. -/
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

def densityMap : X →L[ℝ] Mat :=
  LinearMap.toContinuousLinearMap {
    toFun := density
    map_add' := fun a b => by ext; simp [density,add_div]
    map_smul' := fun t a => by ext; simp [density,mul_div_assoc] }

structure NormalPath (z : Observer) (B : ℝ) (P D : X) where
  Q : ℝ → Mat
  v : ℝ → X
  m : ℝ → X
  q0 : Q 0 = z.q
  v0 : v 0 = z.velocity
  m0 : m 0 = P
  dq : HasDerivAt Q z.normalQ 0
  dv : HasDerivAt v z.bend 0
  dm : HasDerivAt m D 0
  legendre : ∀ᶠ t in 𝓝 0, density (m t) * Q t =
    (root (Q t)*B) • rev ((Q t)⁻¹ * curvature (v t)) ∧
    m t 6 = root (Q t) * v t 6

variable {z} {P D : X} {B : ℝ} (u : NormalPath z B P D)
include p u
theorem NormalPath.pi :
    z.piRate (density P) (density D) * z.q = (volumeAt z.site.1 * B) • z.tensor := by
  have r := u.legendre.self_of_nhds.1
  rw [u.q0,u.m0,u.v0] at r
  refine z.cancel p r ?_
  have d : HasDerivAt (fun t => density (u.m t)) (density D) 0 :=
    densityMap.hasFDerivAt.comp_hasDerivAt 0 u.dm
  have y := d.fun_mul u.dq
  rw [u.m0,u.q0] at y
  exact y.unique ((z.pathTensor p u.q0 u.v0 u.dq u.dv B).congr_of_eventuallyEq
    (u.legendre.mono fun _ h => h.1))

theorem NormalPath.matter :
    z.scalarRate (P 6) (D 6) =
      volumeAt z.site.1 * (z.bend 6 + z.W.trace * z.velocity 6) := by
  have r := u.legendre.self_of_nhds.2
  rw [u.q0,u.m0,u.v0] at r
  apply z.scalarCancel r
  have d : HasDerivAt (fun t => u.m t 6) (D 6) 0 :=
    scalarMap.hasFDerivAt.comp_hasDerivAt 0 u.dm
  exact d.unique ((z.pathScalar p u.q0 u.v0 u.dq u.dv).congr_of_eventuallyEq
    (u.legendre.mono fun _ h => h.2))

def pairing (L : Mat) (P D w : X) :=
  2 * ((density D + L * density P + density P * Lᵀ - L.trace • density P) *
    curvature w).trace + (D 6 - L.trace * P 6) * w 6

theorem NormalPath.rate (w : X) :
    pairing z.shift P D w =
      2 * (volumeAt z.site.1 * B) * (z.tensor * shape z.site.1 w).trace +
      volumeAt z.site.1 * (z.bend 6 + z.W.trace * z.velocity 6) * w 6 := by
  have e : curvature w = z.q * shape z.site.1 w := by
    change _ = z.q * (z.A * curvature w)
    rw [← Matrix.mul_assoc,z.right p,one_mul]
  change 2 * (z.piRate (density P) (density D) * curvature w).trace +
    z.scalarRate (P 6) (D 6) * w 6 = _
  rw [e,← Matrix.mul_assoc,NormalPath.pi p u,Matrix.smul_mul,Matrix.trace_smul,
    smul_eq_mul,NormalPath.matter p u]
  ring

end Observer
end Gravity.ClockRecursion.Space
