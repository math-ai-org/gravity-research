module
public import Gravity.ClockEulerWeak

/-! A single smooth field and momentum domain. Each occupied point
belongs to the analytic component of zero momentum. One normalization
at a reference jet fixes the constants on the entire field range. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion.Space
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff Matrix Matrix.Norms.Operator
open Potential
open Jet (smooth Triple Quad)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {π : E →L[ℝ] Site} {J : Prolongation E} {F : Potential.Normal.Polynomial}
  {H : E → X → ℝ} {Ω : Set E} {W : Set (E × X)} {z : E} {P : X}

structure Model (π : E →L[ℝ] Site) (F : Potential.Normal.Polynomial) (H : E → X → ℝ)
    (Ω : Set E) (W : Set (E × X)) where
  order : OrderTwo π F H Ω
  opened : IsOpen Ω
  shift : scalarSymmetry π H Ω
  ref : E
  mem : ref ∈ Ω
  sign : positiveEnergy π H ref
  unit : quadratic H (ref,axis 6) = volumeAt (π ref).1 / 2
  domain : IsOpen W
  regular : ContDiffOn ℝ ∞ (Function.uncurry H) W
  inside : ∀ z P, (z,P) ∈ W → z ∈ Ω
  analytic : ∀ z P, (z,P) ∈ W → ∃ D, IsPreconnected D ∧ 0 ∈ D ∧
    AnalyticOnNhd ℝ (H z) D ∧ P ∈ D

namespace Model
variable (m : Model π F H Ω W) (a : (z,P) ∈ W)
include m a

def B := F.coefficients.b ((π m.ref).1 6)
def U := F.coefficients.U ((π m.ref).1 6)

omit a in
theorem positive : 0 < m.B := (m.order.signs m.opened m.shift m.mem m.sign).1

omit [FiniteDimensional ℝ E] in
theorem spatial : (metric (π z).1).PosDef := m.order.positive (m.inside z P a)

theorem identify : H z P = canonical m.B m.U (π z) P ∧
    density P = TorusADMFlux.momentum m.B (metric (π z).1) (curvature (momentum (H z) P)) ∧
    P 6 = volumeAt (π z).1 * momentum (H z) P 6 ∧
    reversed m.B (mixed (π z).1 P) = shape (π z).1 (momentum (H z) P) := by
  have r := m.order.range m.opened
  have i := m.inside z P a
  obtain ⟨D,d,k,g,h⟩ := m.analytic _ _ a
  have v := r.metricMomentum m.opened i d k g h m.shift
  have u := r.matterMomentum m.opened i d k g h m.shift
  have e : F.coefficients.b ((π z).1 6) = m.B := congrFun
    (r.constantB m.opened m.shift m.mem) _
  have l : F.coefficients.c ((π z).1 6) = -1/2 := by
    rw [r.constantC m.opened m.shift m.mem]
    exact m.order.scalarUnit m.opened m.shift m.mem m.unit
  have t := r.normalized m.opened i d k g h m.shift (e.symm ▸ m.positive.ne') l
  rw [e,r.constantU m.opened m.shift m.mem] at t
  rw [e] at v
  rw [l] at u
  norm_num at u
  exact ⟨t,v,u,(invert m.positive.ne' (mixedFormula (m.spatial a) v)).symm⟩

end Model
end Gravity.ClockRecursion.Space
