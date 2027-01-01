module
public import Gravity.ClockEinsteinRegular

/-! At each event the two readings give the normal and mixed equations.
The weak Hamilton equation gives the six spatial equations and the
scalar wave equation for the same observed spacetime. -/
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
include a hx m
theorem field :
    let z := Z.observer π H t x
    z.wave = 0 ∧ ∀ i j, z.equations m.B m.U i j := by
  let z := Z.observer π H t x
  obtain ⟨s,e,h⟩ := a.honestSite hx
  have v : z.q.PosDef := h
  have k : Potential.Normal.compatible z.site := s
  obtain ⟨l,d⟩ := Reading.both a.tests a.preserved a.spatial hx
  obtain ⟨r,u,w,_⟩ := m.identify (a.domain x hx)
  have g := z.normal k v m.positive u w (r.symm.trans l)
  have j (i : I) : z.equations m.B m.U none (some i) ∧ z.equations m.B m.U (some i) none := by
    have p : (metric (Space.fields π (Z.state t).data x).1).PosDef := (a.contact x hx).symm ▸ h
    refine Observer.mixedEquation (honest π ((Z.state t).chart.smooth 0)) p
      (Z.state t).smooth (a.measured hx m) m.U ?_ i ?_
    · erw [a.contact x hx]
      exact w
    erw [a.contact x hx]
    exact d i
  have q := m.point a.openPatch a.lapse ((Z.state t).chart.smooth 0) (Z.state t).smooth
    a.tests.1 a.domain a.contact (fun w _ hy => a.pairingRegular hy w) a.dynamics.2 hx
  obtain ⟨t',b⟩ := Observer.spatialEquation (U := m.U) k v m.positive
    (a.pathData hx m) (a.lapseData hx) e a.lapse q
  refine ⟨t',?_⟩
  rintro (_|i) (_|j')
  · exact g
  · exact (j j').1
  · exact (j i).2
  · exact b i j'

end Solution
end History
end Gravity.ClockRecursion.Space
