module
public import Gravity.ClockStaticCriterion

/-! Specialization to the physical ADM data after the canonical
momentum translation. The two hypotheses use the constraints on U
only, without a global evolution. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockStatic
open Filter Set Topology
open TorusModes TorusParseval TorusScheme
open ClockLocal (Jet)
open SpinChart SpinRealization SpinRows SpinWave SpinFourier
open ClockDecode
open ClockExperiment (Spin)
open scoped ComplexConjugate ComplexInnerProductSpace ContDiff
variable {s m : ℕ} (h : 6 ≤ s) {F G : Jet → ℝ} {x : Phase}
  {profile : Profile} [Coding profile] {U : Set Torus}
open TorusCoefficients (order)
open ClockSlice (valid phaseData)
open ClockLocal (jet)
open TorusADM (Split Shift Spatial)
open TorusJetDensity (base)
open scoped Matrix.Norms.Operator
variable {B : ℝ} (nz : B ≠ 0) (ax : valid (order h) x)

include nz ax in
theorem admEnergy : Regular h x (ClockLocal.energy B) := by
  filter_upwards [(ClockLocal.regular h).mem_nhds ax] with y hy z
  obtain ⟨_,_,a⟩ := ClockLocal.splitAt h hy z
  exact ClockLocal.smoothEnergy nz (y := jet h y z) a

include nz ax in
theorem admMomentum (i : Fin 3) : Regular h x (ClockLocal.momentum B i) := by
  filter_upwards [(ClockLocal.regular h).mem_nhds ax] with y hy z
  obtain ⟨_,_,a⟩ := ClockLocal.splitAt h hy z
  exact ClockLocal.smoothMomentum nz (y := jet h y z) a i

theorem admCriterion (sm : SmoothData x) (op : IsOpen U) :
    let D := phaseData (order h) B x ax
    NoClock h (admEnergy h nz ax) U (admMomentum h nz ax) ↔
      (∀ z ∈ U, TorusCanonical.H B D z = 0) ∧
      (∀ i z, z ∈ U → TorusCanonical.Hi B D z i = 0) ∧ Commutes h (ClockLocal.energy B) x U := by
  intro D
  rw [criterion h _ U _ sm op]
  simp only [D,ClockLocal.energyValue h ax,ClockLocal.momentumValue h nz ax]

end Gravity.ClockStatic
