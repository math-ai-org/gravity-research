module
public import Gravity.ClockNormalPolynomial

/-! Classification from normal-coordinate covariance and configuration
readings. The sections may carry higher spatial derivatives in H. -/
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
open Gravity.ClockRecursion.Potential.Normal
variable {Ω : Set B} {z : B} {F : Normal.Polynomial}

theorem invariantDensity (C : Coefficients) (p : Site) :
    C.energy p =
      volumeAt p.1 * (C.b (p.1 6) * tr (upper p.1) (ricci p) +
        C.e (p.1 6) * tr (upper p.1) (Hess p) +
        C.c (p.1 6) * tr (upper p.1) (outer p.2.1.2) - C.U (p.1 6)) := by
  unfold Coefficients.energy
  congr 2
  simp only [Jet.potential,tr,Hess,ricci,Γ,outer,Finset.mul_sum,← Finset.sum_add_distrib,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Spatial covariance of the order-two rest polynomial, and local
charts carrying the configuration reading. -/
structure OrderTwo (π : B →L[ℝ] Site) (F : Normal.Polynomial)
    (H : B → X → ℝ) (Ω : Set B) : Prop where
  cov : ∀ z ∈ Ω, F.covariantAt (π z) (-H z 0 / volumeAt (π z).1)
  symmetric : ∀ z ∈ Ω, ∀ i j, sym ((π z).2.2.1 i j)
  charts : ∀ z ∈ Ω, ∃ q : SectionData B, q.b q.origin = z ∧ (∀ x, q.b x ∈ Ω) ∧
    prolongs π q.J ∧ q.reads H ∧ At (π ∘ q.b) q.g q.origin

namespace OrderTwo
variable (d : OrderTwo π F H Ω)
include d

theorem positive (hz : z ∈ Ω) : (metric (π z).1).PosDef := by
  obtain ⟨q,e,_,_,_,a⟩ := d.charts z hz
  rw [← e]
  exact a.pos

theorem regular (hz : z ∈ Ω) : Regular H z := by
  obtain ⟨q,e,_,_,m,_⟩ := d.charts z hz
  exact e ▸ q.regular m q.origin

theorem identifiesRest (hz : z ∈ Ω) : H z 0 = -F.coefficients.energy (π z) := by
  have pos := d.positive hz
  have h : compatible (π z) := by
    obtain ⟨q,e,_,_,_,a⟩ := d.charts z hz
    refine ⟨?_,d.symmetric z hz⟩
    rw [← e]
    exact a.symmetricG
  have t := F.classified h (d.cov z hz) pos
  have v : 0 < volumeAt (π z).1 := Real.sqrt_pos.mpr pos.det_pos
  rw [invariantDensity,mul_comm (volumeAt _),← (div_eq_iff v.ne').mp t,neg_neg]

theorem range (op : IsOpen Ω) : chartRange π F.coefficients H Ω := by
  intro y hy
  obtain ⟨q,e,u,j,m,a⟩ := d.charts y hy
  refine ⟨q,e,u,⟨fun x => d.positive (u x),j,?_,m⟩,a⟩
  intro x
  filter_upwards [op.eventually_mem (u x)] with w hw
  exact ⟨d.regular hw,d.identifiesRest hw⟩

variable [FiniteDimensional ℝ B]

theorem classification (op : IsOpen Ω) (hz : z ∈ Ω) {U : Set X}
    (con : IsPreconnected U) (zero : 0 ∈ U) (ha : AnalyticOnNhd ℝ (H z) U)
    {P : X} (hp : P ∈ U) :
    let w := momentum (H z) P
    momentum (F.coefficients.closed (π z)) w = P ∧
      H z P = (∑ i, P i * w i) - F.coefficients.closed (π z) w :=
  (d.range op).closedClass op hz con zero ha hp

end OrderTwo
end Potential
end Gravity.ClockRecursion
