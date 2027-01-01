module
public import Gravity.ClockEinsteinBox

/-! Substitute the Legendre relations in the independently computed
configuration derivative. -/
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

theorem forceValue (n : Lapse z N x) (w : X) :
    let L := shape z.site.1 w
    force z.site N x w = volumeAt z.site.1 * N x *
      (L.trace * z.spatialScalar - 2 * z.pair w (ricci z.site) +
        2 * (z.pair w z.accelerationD - L.trace * z.lapN)) := by
  have v (R : Matrix3) : tr R (hess z.site N x) = N x * tr R z.accelerationD := by
    simp only [tr,n.hessEq,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [force,response,shear,v,pair,spatialScalar,lapN]
  ring

include p in
theorem legendreFlow (b : 0 < B) (u : NormalPath z B P D) :
    mixed z.site.1 P = B • rev z.W ∧ reversed B (mixed z.site.1 P) = z.W ∧
    gravitational B z.site.1 P = B * ((z.W*z.W).trace - z.W.trace^2) ∧
    speed z.site.1 P = z.velocity 6 := by
  obtain ⟨e,v⟩ := u.legendre.self_of_nhds
  rw [u.q0,u.v0,u.m0] at e v
  have h : volumeAt z.site.1 ≠ 0 := (volPos (p := z.site) p).ne'
  have l : mixed z.site.1 P = B • rev z.W := by
    change (volumeAt z.site.1)⁻¹ • (density P * z.q) = _
    rw [e]
    change _ • ((volumeAt z.site.1 * B) • _) = _
    rw [mul_smul,inv_smul_smul₀ h]
    rfl
  refine ⟨l,(invert b.ne' l).symm,deWitt b.ne' l,?_⟩
  unfold speed
  rw [v]
  exact mul_div_cancel_left₀ _ h

end Observer
end Gravity.ClockRecursion.Space
