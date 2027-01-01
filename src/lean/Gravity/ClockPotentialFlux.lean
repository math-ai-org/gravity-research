module
public import Gravity.ClockPotentialShape

/-! Identify the canonical momentum with the spatial ADM flux used by
the spin reconstruction. No choice of lapse enters this calculation. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff
open Jet (smooth adjoint partialGrad partialHess evaluate Triple Second)

namespace Potential
open Jet (Spatial firstJet secondJet hessianJet gradientJet)
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {π : B →L[ℝ] Site} {C : Coefficients} {H : B → X → ℝ} {q : SectionData B}
variable {Ω : Set B} {z y : B}
variable [FiniteDimensional ℝ B] {D : Set X} {P : X}
namespace chartRange
variable (r : chartRange π C H Ω) (op : IsOpen Ω) (hz : z ∈ Ω)
  (con : IsPreconnected D) (zero : 0 ∈ D) (ha : AnalyticOnNhd ℝ (H z) D) (hp : P ∈ D)
variable (s : scalarSymmetry π H Ω)
include r op hz con zero ha hp s

theorem metricMomentum :
    density P = TorusADMFlux.momentum (C.b ((π z).1 6)) (metric (π z).1)
      (curvature (momentum (H z) P)) := by
  ext i j
  rw [r.tensorMomentum op hz con zero ha hp,Coefficients.second,Coefficients.principalAt,
    principal,r.zeroE op s hz,TorusADMFlux.momentum,Matrix.smul_apply,Matrix.sub_apply,
    Matrix.smul_apply]
  let u := (π z).1
  let w := momentum (H z) P
  change volumeAt u * (2*C.b (u 6) * (raised (upper u) (tensor w) i j -
    tr (upper u) (tensor w) * upper u i j) + 0 * w 6 * upper u i j) / 2 =
    (C.b (u 6) * volumeAt u) * ((shape u w * (metric u)⁻¹) i j -
      (shape u w).trace * upper u i j)
  rw [doubleRaise,shapeTrace]
  ring

theorem matterMomentum :
    P 6 = -2 * C.c ((π z).1 6) * volumeAt (π z).1 * momentum (H z) P 6 := by
  have t := r.scalarMomentum op hz con zero ha hp
  simp only [r.zeroE op s hz] at t
  rw [t]
  simp
  ring

theorem mixedMomentum :
    mixed (π z).1 P = C.b ((π z).1 6) • (shape (π z).1 (momentum (H z) P) -
      (shape (π z).1 (momentum (H z) P)).trace • (1 : Mat)) :=
  mixedFormula (r.positive hz) (r.metricMomentum op hz con zero ha hp s)

omit s in
theorem kineticEnergy :
    H z P = C.kinetic (π z).1 (momentum (H z) P) - C.energy (π z) := by
  rw [r.halfPair op hz con zero ha hp,r.conjugacy op hz con zero ha hp,
    ← quadraticForm (r.regular hz),r.secondOrder op hz]

end chartRange
end Potential
end Gravity.ClockRecursion
