module
public import Gravity.ClockPotentialFormula

/-! The identity for the Lagrangian germ determines the energy and
conjugate momenta at every point of the connected analytic domain. -/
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

theorem analyticClosed (C : Coefficients) (p : Site) (v : X) :
    AnalyticAt ℝ (C.closed p) v := by
  have k (i j : I) : AnalyticAt ℝ (fun w => tensor w i j) v :=
    (ContinuousLinearMap.proj (slot i j) : X →L[ℝ] ℝ).analyticAt _
  have t : AnalyticAt ℝ (fun w => tr (upper p.1) (tensor w)) v :=
    Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ =>
      analyticAt_const.mul (k i j)
  have r (i j : I) : AnalyticAt ℝ (fun w => raised (upper p.1) (tensor w) i j) v :=
    Finset.analyticAt_fun_sum _ fun a _ => Finset.analyticAt_fun_sum _ fun b _ =>
      analyticAt_const.mul (k a b)
  have n : AnalyticAt ℝ (fun w => normSq (upper p.1) (tensor w)) v :=
    Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ =>
      (r i j).mul (k i j)
  have s := (ContinuousLinearMap.proj 6 : X →L[ℝ] ℝ).analyticAt v
  exact analyticAt_const.mul ((((analyticAt_const.add
    (analyticAt_const.mul (n.sub (t.pow 2)))).sub ((analyticAt_const.mul t).mul s)).sub
      (analyticAt_const.mul (s.pow 2))).sub analyticAt_const)

namespace chartRange
variable (r : chartRange π C H Ω) (op : IsOpen Ω) {z : B}
include r op

theorem closedClass (hz : z ∈ Ω) {U : Set X} (con : IsPreconnected U) (zero : 0 ∈ U)
    (ha : AnalyticOnNhd ℝ (H z) U) {P : X} (hp : P ∈ U) :
    let w := momentum (H z) P
    momentum (C.closed (π z)) w = P ∧
      H z P = (∑ i, P i * w i) - C.closed (π z) w := by
  let L := C.closed (π z)
  let v := momentum (H z)
  have d := r.regular hz
  have h := legendre d.analytic d.even d.hessian
  have m : Tendsto v (𝓝 0) (𝓝 0) := by
    simpa only [gradientZero d.analytic d.even] using
      (analyticGradient d.analytic).continuousAt.tendsto
  have e : lagrangian (H z) =ᶠ[𝓝 0] L := r.formula op hz
  have inv : momentum L ∘ v =ᶠ[𝓝 0] id := by
    filter_upwards [m.eventually (e.fderiv (𝕜 := ℝ)),h.2.2.2.2] with p a b
    change momentum L (v p) = p
    unfold momentum
    rw [← a]
    exact b
  have ai : AnalyticOnNhd ℝ (momentum L ∘ v) U :=
    fun p hp => (analyticGradient (analyticClosed C (π z) _)).comp (analyticGradient (ha p hp))
  refine ⟨ai.eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_id) con zero inv hp,?_⟩
  have af : AnalyticOnNhd ℝ (fun p => (∑ i, p i * v p i) - L (v p)) U := by
    intro p h'
    have s := analyticGradient (ha p h')
    refine AnalyticAt.sub ?_ ((analyticClosed C (π z) _).comp s)
    refine Finset.analyticAt_fun_sum _ fun i _ => ?_
    have k := (ContinuousLinearMap.proj i : X →L[ℝ] ℝ).analyticAt
    exact (k p).mul ((k (v p)).comp s)
  suffices t : H z =ᶠ[𝓝 0] fun p => (∑ i, p i * v p i) - L (v p) from
    ha.eqOn_of_preconnected_of_eventuallyEq af con zero t hp
  filter_upwards [m.eventually h.2.2.1,h.2.2.2.2,m.eventually e] with p eq a b
  change momentum (lagrangian (H z)) (v p) = p at a
  rw [a,b] at eq
  exact eq

end chartRange
end Potential
end Gravity.ClockRecursion
