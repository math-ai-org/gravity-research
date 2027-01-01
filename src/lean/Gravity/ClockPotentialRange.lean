module
public import Gravity.ClockPotentialQuadratic

/-! Openness in the field jets. Independent scalar and gradient changes
come from genuine variations of the field supported in a coordinate ball. -/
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

def slope (π : B →L[ℝ] Site) : B →L[ℝ] (I → ℝ) :=
  (ContinuousLinearMap.snd ℝ _ _).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp π))

theorem raiseInjective {p : Site} (h : (metric p.1).PosDef) (u v : I → ℝ)
    (e : ∀ i, ∑ j, upper p.1 i j * u j = ∑ j, upper p.1 i j * v j) : u = v := by
  have y : ((metric p.1)⁻¹).mulVec u = ((metric p.1)⁻¹).mulVec v := funext e
  have r := congrArg (metric p.1).mulVec y
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.det_pos.ne'),Matrix.one_mulVec,
    Matrix.one_mulVec] at r
  exact r

theorem live {f : Patch → Site} {g : Geometry} {x : Patch}
    (a : At f g x) (h : (f x).2.1.2 ≠ 0) : ∃ i, g.u x i ≠ 0 := by
  by_contra! e
  apply h
  apply raiseInjective a.pos
  intro i
  rw [a.slope] at e
  simpa only [raisedGrad,Pi.zero_apply,mul_zero,Finset.sum_const_zero] using e i

variable {Ω : Set B}

def chartRange (π : B →L[ℝ] Site) (C : Coefficients) (H : B → X → ℝ) (Ω : Set B) :=
  ∀ z ∈ Ω, ∃ q : SectionData B, q.b q.origin = z ∧ (∀ x, q.b x ∈ Ω) ∧
    Model π C H q ∧ At (π ∘ q.b) q.g q.origin

namespace chartRange
variable (r : chartRange π C H Ω) {z : B}

include r

theorem regular (hz : z ∈ Ω) : Regular H z := by
  obtain ⟨q,e,_,m,_⟩ := r z hz
  exact e ▸ q.regular m.configuration q.origin

theorem positive (hz : z ∈ Ω) : (metric (π z).1).PosDef := by
  obtain ⟨q,e,_,m,_⟩ := r z hz
  exact e ▸ m.positive q.origin

theorem rest (hz : z ∈ Ω) : H z 0 = -C.energy (π z) := by
  obtain ⟨q,e,_,m,_⟩ := r z hz
  exact e ▸ (m.rest q.origin).self_of_nhds.2

theorem vary (hz : z ∈ Ω) (t : ℝ) (u : I → ℝ) :
    ∃ v, π v = (t • axis 6,(0,u),0) := by
  obtain ⟨q,_,_,m,_⟩ := r z hz
  obtain ⟨η,d,_,a,b,c⟩ := Jet.realize t u 0
  have h : ContDiff ℝ ∞ (alongAxis 6 η) := d.smul contDiff_const
  refine ⟨q.J.op (alongAxis 6 η) 0,?_⟩
  rw [m.derivative _ h]
  rw [show derivatives (alongAxis 6 η) 0 = _ from axisVariation 6 d 0]
  have eq : Jet.symm (0 : Matrix3) = 0 := by ext; simp [Jet.symm]
  have one : axis 6 6 = 1 := by simp [axis]
  ext <;> simp [Coefficients.change,a,b,c,eq,pureScalar,firstJet,secondJet,one]

theorem nonzero (hz : z ∈ Ω) : slope π ≠ 0 := by
  obtain ⟨v,e⟩ := r.vary hz 0 1
  intro n
  have h : (π v).2.1.2 = 0 := DFunLike.congr_fun n v
  rw [e] at h
  exact one_ne_zero h

end chartRange
end Potential
end Gravity.ClockRecursion
