module
public import Gravity.ClockReadingHamiltonian

/-! Localize the variation in a spatial flow by varying only the
lapse. Smoothness is needed near the unperturbed field jet. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff
open Jet (smooth adjoint partialGrad partialHess evaluate Triple Second)

namespace Reading
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {H : B → X → ℝ} {J : Prolongation B} {O : Set Patch}
  {N M : Patch → ℝ} {P Q R : Patch → X} {x : Patch}
open Potential (Site metric)
variable {π : B →L[ℝ] Site}
variable {z : State B} {g : Curve B}

def pathEnergy (H : B → X → ℝ) (g : Curve B) (p : ℝ × Patch) :=
  (g p.1).density H p.2

def change (F : ℝ × Patch → ℝ) (y : Patch) := fderiv ℝ F (0,y) (1,0)

theorem pathDerivative {F : ℝ × Patch → ℝ} (d : ContDiffAt ℝ 1 F (0,x)) :
    HasDerivAt (fun t => F (t,x)) (change F x) 0 := by
  have h := (hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) x)
  exact (d.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt 0 h

theorem coordinateTest {F : ℝ × Patch → ℝ} (o : IsOpen O) (hx : x ∈ O)
    (d : ∀ y ∈ O, ContDiffAt ℝ 1 F (0,y))
    (h : ∀ N, test O N → HasDerivAt (fun t => ∫ y, N y * F (t,y)) 0 0) :
    change F x = 0 := by
  obtain ⟨b,w,c,e,l⟩ := SpinSymbol.cutoff (K := {x}) isCompact_singleton o
    (singleton_subset_iff.mpr hx)
  have u : Continuous (fun y => b y * change F y) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    by_cases hy : y ∈ O
    · exact w.continuous.continuousAt.mul
        (((d y hy).continuousAt_fderiv one_ne_zero).comp (f := fun z : Patch => ((0:ℝ),z))
          (continuousAt_const.prodMk_nhds continuousAt_id) |>.clm_apply continuousAt_const)
    apply (continuousAt_const (y := (0:ℝ))).congr
    filter_upwards [l y hy] with z h
    simp [h]
  have v : b x * change F x = 0 := by
    refine ScalarLocalization.localize (μ := volume) u ?_ x
    intro ζ a _
    let N := fun y => ζ y ^ 2 * b y
    have n : test O N := by
      refine ⟨(a.pow 2).mul w,c.mul_left,?_⟩
      intro y hy
      filter_upwards [l y hy] with z hz
      simp [N,hz]
    have t (y) (hy : y ∈ tsupport N) : ContDiffAt ℝ 1 F (0,y) := by
      apply d
      by_contra no
      exact (notMem_tsupport_iff_eventuallyEq.mpr (n.2.2 y no)) hy
    have p := (Jet.smearDerivative n.1 n.2.1 F t (change F)
      (fun y hy => pathDerivative (t y hy))).2
    simpa only [N,mul_assoc] using p.unique (h N n)
  simpa [(e x rfl).self_of_nhds] using v

theorem energyRegular (a : z.readings J H O) (s : variation z g) (hx : x ∈ O) :
    ContDiffAt ℝ 1 (pathEnergy H g) (0,x) := by
  have e : ((g 0).data x,(g 0).P x) ∈ z.chart.W := by
    rw [s.1]
    exact a.2.1 x hx
  have d := a.1.smooth.contDiffAt (z.chart.opened.mem_nhds e)
  exact (d.comp (f := fun y : ℝ × Patch => ((g y.1).data y.2,(g y.1).P y.2))
    (0,x) (s.2.1.prodMk s.2.2).contDiffAt).of_le (by simp)

end Reading
end Gravity.ClockRecursion
