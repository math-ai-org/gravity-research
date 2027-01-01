module
import Mathlib.Analysis.Normed.Module.HahnBanach
public import Gravity.ClockRotatedReadout
public import Gravity.ClockStaticReading

/-! At any regular cutoff, a pulse which moves the decoded phase
point has positive limiting information on independent copies. -/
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
variable {s m : ℕ} (h : 6 ≤ s) {F G : Jet → ℝ} {x : Phase} (r : Regular h x F)
  {profile : Profile} [Coding profile] (U : Set Torus)
open ClockQuadratureTime
open ClockSymbol (velocity)
open ClockPackets (centerPoint)

open ClockReadout
open ClockSymbol (reading)

theorem still (hz : seed s m x ∈ region m) (v : H)
    (a : let W := device h r U m
         ∃ k : ℝ, SpinCopy.rowH W.o W.n (W.C v) ClockPackets.reference ClockPackets.reference = k • ClockPackets.reference) :
    ClockHamilton.vector (read h r m v) (seed s m x) = 0 := by
  let W := device h r U m
  let D := apparatus h r m
  let w := ClockHamilton.vector (read h r m v) (seed s m x)
  have e : fderiv ℝ (ClockLie.embed (chart m) D.o) (seed s m x) w = 0 := by
    rw [show fderiv ℝ (ClockLie.embed (chart m) D.o) (seed s m x) w =
        velocity (scaled W.n W.c) (W.F 0 v) (point (centerPoint W.o)) from
          (tangent h r U hz v).symm,start W v rfl]
    exact ClockReadout.stationary W.self W.law a
  obtain ⟨L,_,k⟩ := exists_dual_vector'' ℝ w
  have b := ClockLie.dualValue D hz (atlas m).smooth (inside _ _ hz) L w
  rw [e,map_zero,k] at b
  exact norm_eq_zero.mp b.symm

theorem independent (hz : seed s m x ∈ region m) (v : H) :
    let W := device h r U m
    let A := SpinCopy.rowH W.o W.n (W.C v) ClockPackets.reference
    ∀ q : ∀ J, Fin J → Many (Option (Spin m)) W.n,
      (∀ J j, ‖q J j‖ = 1) → Concentrates W (fun J => independentState (q J)) →
      Tendsto (fun J => reading W (W.C v) J (independentState (q J))) atTop
        (𝓝 (4 * W.n * variance A ClockPackets.reference)) ∧
      (ClockHamilton.vector (read h r m v) (seed s m x) ≠ 0 →
        0 < 4 * W.n * variance A ClockPackets.reference) := by
  intro W A q unit conc
  have span : ray ClockPackets.reference ∈ Submodule.span ℝ (Set.range W.o) :=
    rotatedSpan (ClockDecode.unitary (chart m) (seed s m x)) (apparatus h r m).span
  have ref : ‖(ClockPackets.reference : ClockPackets.One (Spin m))‖ = 1 := by simp [ClockPackets.reference]
  obtain ⟨k,e⟩ := ClockReadout.information ref W.positive unit W.self span conc.2 (W.realC v)
  exact ⟨k, fun move => e.mpr (fun a => move (still h r U hz v a))⟩

end Gravity.ClockStatic
