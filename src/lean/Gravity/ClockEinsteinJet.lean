module
public import Gravity.ClockEinsteinLapse

/-! Reconstruct the spatial field jets and differentiate the momentum
gradient along the history in the open regular chart. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion.Space
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff Matrix Matrix.Norms.Operator
open Potential
open Jet (smooth Triple Quad)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {π : E →L[ℝ] Site} {J : Prolongation E} {F : Potential.Normal.Polynomial}
  {H : E → X → ℝ} {Ω : Set E} {W : Set (E × X)}
  {O : Set Patch} {t : ℝ} {x : Patch}

namespace History
variable {Z : History E} (a : Z.Solution π J H W O t) (hx : x ∈ O)
variable (m : Model π F H Ω W)
namespace Solution

include a
theorem openPatch : IsOpen O := a.tests.2.2.1.openSet

theorem contact (x : Patch) (h : x ∈ O) :
    Space.fields π (Z.state t).data x = Z.site π (t,x) := by
  have e := Reading.genuine a.tests
  have v : ContDiff ℝ ∞ (fun y => (π ((Z.state t).data y)).1) :=
    (π.contDiff.comp ((Z.state t).chart.smooth 0)).fst
  exact (e.1 _ v x).symm.trans (congrArg π (e.2 x h).1.symm)

include hx
theorem honestSite :
    Potential.Normal.compatible (Z.site π (t,x)) ∧ exactTrace (Z.site π (t,x)) ∧
      (metric (Z.site π (t,x)).1).PosDef := by
  have v := honest π ((Z.state t).chart.smooth 0)
  have k : (metric (Z.site π (t,x)).1).PosDef :=
    ((Reading.genuine a.tests).2 x hx).2.pos
  rw [← a.contact x hx] at k ⊢
  exact ⟨v.compatible x,honestTrace v k,k⟩

theorem metricRegular : ContDiffAt ℝ ∞ (Z.metricAt π) (t,x) :=
  smoothMetric.contDiffAt.comp (t,x) (π.contDiff.contDiffAt.comp (t,x) (a.fields x hx)).fst

include m
theorem velocity : ContDiffAt ℝ ∞ (Z.vel H) (t,x) :=
  by
    have d := velocityRegular (H := H) (x := (Z.data (t,x),Z.covector (t,x)))
      (m.regular.contDiffAt (m.domain.mem_nhds (a.domain x hx)))
    exact (d.comp (f := fun y => (Z.data y,Z.covector y)) (t,x)
      ((a.fields x hx).prodMk (a.momenta x hx))).snd

theorem shapeRegular : ContDiffAt ℝ ∞ (Z.shapeAt π H) (t,x) :=
  ((GraphRank.smoothInv (a.honestSite hx).2.2.isUnit).comp (t,x) (a.metricRegular hx)).mul
    (Observer.form.contDiff.contDiffAt.comp (t,x) (a.velocity hx m))

theorem nearby : ∀ᶠ y in 𝓝 (t,x), (Z.data y,Z.covector y) ∈ W :=
  ((a.fields x hx).continuousAt.prodMk_nhds (a.momenta x hx).continuousAt).eventually
    (m.domain.eventually_mem (a.domain x hx))

variable [FiniteDimensional ℝ E]
theorem legendre : ∀ᶠ y in 𝓝 (t,x),
    density (Z.covector y) * Z.metricAt π y =
      (root (Z.metricAt π y) * m.B) • Observer.rev (Z.shapeAt π H y) ∧
      Z.covector y 6 = root (Z.metricAt π y) * Z.vel H y 6 := by
  filter_upwards [a.nearby hx m] with y hy
  obtain ⟨_,q,h,_⟩ := m.identify hy
  exact ⟨scaledDensity (m.spatial hy) q,h⟩

end Solution
end History
end Gravity.ClockRecursion.Space
