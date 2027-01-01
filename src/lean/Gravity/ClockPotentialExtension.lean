module
public import Gravity.ClockPotentialRange

/-! Continuity at the zero gradient and locality of the quadratic coefficient. -/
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
variable [FiniteDimensional ℝ B] {Ω : Set B}

theorem Coefficients.continuousKinetic (C : Coefficients) {u : X} (a : (metric u).PosDef)
    (v : X) : ContinuousAt (fun y => C.kinetic y v) u := by
  have s : ContinuousAt (fun y : X => y 6) u := (continuous_apply _).continuousAt
  have b := C.curvature.continuous.continuousAt.comp s
  have c := C.gradient.continuous.continuousAt.comp s
  have e := C.laplace.continuous.continuousAt.comp s
  have d := (C.laplace.continuous_deriv (by simp)).continuousAt.comp s
  have t : ContinuousAt (fun y => tr (upper y) (tensor v)) u := by
    have h : Continuous (fun A => tr A (tensor v)) := by unfold tr; fun_prop
    exact h.continuousAt.comp (smoothUpper a).continuousAt
  have n : ContinuousAt (fun y => normSq (upper y) (tensor v)) u := by
    have h : Continuous (fun A => normSq A (tensor v)) := by unfold normSq raised; fun_prop
    exact h.continuousAt.comp (smoothUpper a).continuousAt
  exact (smoothVolume a).continuousAt.mul (((b.mul (n.sub (t.pow 2))).add
    ((e.mul t).mul continuousAt_const)).add ((d.sub c).mul continuousAt_const))

namespace chartRange
variable (r : chartRange π C H Ω) (op : IsOpen Ω) {z : B}
include r op

theorem secondOrder (hz : z ∈ Ω) (v : X) : quadratic H (z,v) = C.kinetic (π z).1 v := by
  have d : ContinuousAt (fun y => quadratic H (y,v)) z :=
    (regularQuadratic (r.regular hz) v).continuousAt.comp (f := fun y : B => (y,v))
      (continuousAt_id.prodMk_nhds continuousAt_const)
  have c : ContinuousAt (fun y => C.kinetic (π y).1 v) z :=
    (C.continuousKinetic (u := (π z).1) (r.positive hz) v).comp (f := fun y => (π y).1) π.continuous.continuousAt.fst
  apply sub_eq_zero.mp
  apply extendSlope (r.nonzero hz) op (f := fun y => quadratic H (y,v) - C.kinetic (π y).1 v)
    hz (d.sub c)
  intro y hy nz
  obtain ⟨p,e,_,m,a⟩ := r y hy
  rw [← e] at nz ⊢
  exact sub_eq_zero.mpr (m.secondOrder p.inside a (live a nz) v)

theorem exchangeZero (hz : z ∈ Ω) (v : X) (d : B) (h : (π d).1 = 0) :
    fderiv ℝ (slice (scaled H) 2) (z,v) (d,0) = 0 := by
  rw [← quadraticRate (r.regular hz),
    ← ((regularQuadratic (r.regular hz) v).differentiableAt (by simp)).lineDeriv_eq_fderiv]
  let u := fun t : ℝ => z + t • d
  have t : Tendsto u (𝓝 0) (𝓝 z) := by
    have s : Continuous u := by unfold u; fun_prop
    simpa [u] using s.tendsto 0
  have e : (fun t : ℝ => quadratic H ((z,v) + t • (d,0))) =ᶠ[𝓝 0]
      fun _ => C.kinetic (π z).1 v := by
    filter_upwards [t.eventually (op.eventually_mem hz)] with b hb
    change quadratic H (u b,v + b • (0:X)) = _
    rw [smul_zero,add_zero,r.secondOrder op hb]
    simp [u,h]
  rw [lineDeriv,e.deriv_eq]
  simp

end chartRange
end Potential
end Gravity.ClockRecursion
