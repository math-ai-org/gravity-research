module
public import Gravity.ClockPotentialTranslation

/-! Pure trace and scalar velocities distinguish the two kinetic
coefficients. The overall volume is unchanged by scalar translation. -/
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

theorem traceNorm {u : X} (p : (metric u).PosDef) :
    normSq (upper u) (covariant u) = 3 := by
  simp only [normSq,raiseMetric p]
  exact traceMetric p

theorem Coefficients.traceKinetic (C : Coefficients) {u : X} (p : (metric u).PosDef) :
    C.kinetic u (traceAxis u) = volumeAt u * (C.b (u 6) * (-6)) := by
  simp only [kinetic,traceTensor,traceScalar,traceMetric p,traceNorm p]
  ring

theorem Coefficients.scalarKinetic (C : Coefficients) (u : X) :
    C.kinetic u (axis 6) = volumeAt u * (deriv C.e (u 6) - C.c (u 6)) := by
  have o : axis 6 6 = 1 := by simp [axis]
  simp [kinetic,pureScalar,o,normSq,tr]

variable [FiniteDimensional ℝ B]
namespace chartRange
variable (r : chartRange π C H Ω) (op : IsOpen Ω) (s : scalarSymmetry π H Ω)
include r op s

omit r op [FiniteDimensional ℝ B] in
theorem translate (hz : z ∈ Ω) (φ : ℝ) :
    ∃ y ∈ Ω, (π y).1 6 = φ ∧ metric (π y).1 = metric (π z).1 ∧
      (π y).2 = (π z).2 ∧ H y =ᶠ[𝓝 0] H z := by
  obtain ⟨y,a,b,c,d⟩ := s z hz (φ - (π z).1 6)
  exact ⟨y,a,by simp [b,axis],by rw [b,shiftMetric],c,d⟩

theorem constantB (hz : z ∈ Ω) : C.b = fun _ => C.b ((π z).1 6) := by
  funext φ
  obtain ⟨y,a,b,h,_,d⟩ := translate s hz φ
  have t : traceAxis (π y).1 = traceAxis (π z).1 := by
    unfold traceAxis covariant
    rw [h]
  have e := r.kineticCongr op hz a d (traceAxis (π y).1)
  rw [C.traceKinetic (r.positive a),t,C.traceKinetic (r.positive hz),b,
    show volumeAt (π y).1 = volumeAt (π z).1 by rw [volumeAt,h,volumeAt]] at e
  have v : 0 < volumeAt (π z).1 := Real.sqrt_pos.mpr (r.positive hz).det_pos
  exact mul_right_cancel₀ (by norm_num : (-6:ℝ) ≠ 0) (mul_left_cancel₀ v.ne' e)

theorem zeroE (hz : z ∈ Ω) : C.e = 0 := by
  funext φ
  obtain ⟨y,a,b,_⟩ := translate s hz φ
  have e := r.coupling op a
  rw [b,r.constantB op s hz] at e
  simpa using e

theorem constantC (hz : z ∈ Ω) : C.c = fun _ => C.c ((π z).1 6) := by
  funext φ
  obtain ⟨y,a,b,h,_,d⟩ := translate s hz φ
  have e := r.kineticCongr op hz a d (axis 6)
  rw [C.scalarKinetic,C.scalarKinetic,b,r.zeroE op s hz,
    show volumeAt (π y).1 = volumeAt (π z).1 by rw [volumeAt,h,volumeAt]] at e
  have v : 0 < volumeAt (π z).1 := Real.sqrt_pos.mpr (r.positive hz).det_pos
  simpa using (mul_left_cancel₀ v.ne' e)

end chartRange
end Potential
end Gravity.ClockRecursion
