module
public import Gravity.ClockEinsteinJet

/-! Supply both the spatial and normal derivatives of the very same
Legendre relation. The observer has no independent momentum or shape. -/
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

variable [FiniteDimensional ℝ E]
def pathData (a : Z.Solution π J H W O t) (hx : x ∈ O) (m : Model π F H Ω W) :
    Observer.NormalPath (Z.observer π H t x) m.B (Z.covector (t,x)) (Z.rate Z.covector t x) where
  Q := Z.metricAt π ∘ Z.line t x
  v := Z.vel H ∘ Z.line t x
  m := Z.covector ∘ Z.line t x
  q0 := by simp [line,observer,Observer.q,metricAt]
  v0 := by simp [line,observer]
  m0 := by simp [line]
  dq := by
    have d := Z.lineD ((a.metricRegular hx).differentiableAt (by simp))
    rw [(a.dynamics.1 x hx).1] at d
    exact d
  dv := Z.lineD ((a.velocity hx m).differentiableAt (by simp))
  dm := Z.lineD ((a.momenta x hx).differentiableAt (by simp))
  legendre := by
    have r : Tendsto (Z.line t x) (𝓝 0) (𝓝 (t,x)) := by
      have c : Continuous (Z.line t x) := by unfold line;fun_prop
      simpa [line] using c.tendsto 0
    exact r.eventually (a.legendre hx m)

include m a hx
theorem measured :
    Observer.Related (Z.observer π H t x) m.B (Space.fields π (Z.state t).data)
      (Z.state t).P (fun y => Z.shapeAt π H (t,y)) x := by
  have c : ContDiff ℝ ∞ (fun y : Patch => (t,y)) := by fun_prop
  refine ⟨(a.contact x hx).symm,rfl,fun i => spatialD
    (((a.shapeRegular hx m).comp x c.contDiffAt).differentiableAt (by simp)) i,?_⟩
  filter_upwards [c.continuous.continuousAt.eventually (a.legendre hx m),
    a.openPatch.mem_nhds hx] with y h hy
  rw [a.contact y hy]
  exact h.1

end Solution
end History
end Gravity.ClockRecursion.Space
