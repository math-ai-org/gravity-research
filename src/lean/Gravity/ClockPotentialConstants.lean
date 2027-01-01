module
public import Gravity.ClockPotentialTranslationTest

/-! The remaining constant comes from the rest value. This step
uses scalar translation symmetry of the Hamiltonian itself. -/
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

def minimal (b c U : ℝ) (p : Site) (w : X) :=
  volumeAt p.1 * (-Jet.potential b c 0 (upper p.1) p.2 - U +
    b * (normSq (upper p.1) (tensor w) - tr (upper p.1) (tensor w) ^ 2) -
    c * w 6 ^ 2)

variable [FiniteDimensional ℝ B]
namespace chartRange
variable (r : chartRange π C H Ω) (op : IsOpen Ω) (s : scalarSymmetry π H Ω)
include r op s

theorem constantU (hz : z ∈ Ω) : C.U = fun _ => C.U ((π z).1 6) := by
  funext φ
  obtain ⟨y,a,b,h,j,d⟩ := translate s hz φ
  have v : 0 < volumeAt (π z).1 := Real.sqrt_pos.mpr (r.positive hz).det_pos
  have e := d.eq_of_nhds
  have t : upper (π y).1 = upper (π z).1 := by unfold upper; rw [h]
  have m : volumeAt (π y).1 = volumeAt (π z).1 := by unfold volumeAt; rw [h]
  rw [r.rest a,r.rest hz,neg_inj,Coefficients.energy,Coefficients.energy,m,b,j,t,
    r.constantB op s hz,r.constantC op s hz,r.zeroE op s hz] at e
  exact sub_right_inj.mp (mul_left_cancel₀ v.ne' e)

theorem minimalLaw (hz : z ∈ Ω) (p : Site) :
    C.closed p = minimal (C.b ((π z).1 6)) (C.c ((π z).1 6)) (C.U ((π z).1 6)) p := by
  funext w
  unfold Coefficients.closed minimal
  rw [r.constantB op s hz,r.constantC op s hz,r.constantU op s hz]
  simp
  left
  ring

end chartRange

namespace OrderTwo
variable {F : Normal.Polynomial}

theorem translation (d : OrderTwo π F H Ω) (op : IsOpen Ω) (s : scalarSymmetry π H Ω)
    (hz : z ∈ Ω) {D : Set X} (con : IsPreconnected D) (zero : 0 ∈ D)
    (ha : AnalyticOnNhd ℝ (H z) D) {P : X} (hp : P ∈ D) :
    let C := F.coefficients
    let φ := (π z).1 6
    let L := minimal (C.b φ) (C.c φ) (C.U φ) (π z)
    let w := momentum (H z) P
    momentum L w = P ∧ H z P = (∑ i, P i * w i) - L w := by
  have h := d.classification op hz con zero ha hp
  rw [(d.range op).minimalLaw op s hz] at h
  exact h

end OrderTwo
end Potential
end Gravity.ClockRecursion
