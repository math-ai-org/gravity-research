module
public import Gravity.ClockJointPulses

/-! The classical estimates for the whole normalized Fourier basis are
independent of the selection of a spin state or a sampling set. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockExperiment
open SpinRows SpinWave SpinFourier SpinChart SpinRealization
open ClockDecode ClockQuadratureTime ClockHamilton ClockPhaseSpace ClockCutoff
open TorusModes TorusScheme TorusLimit TorusLegendre TorusDynamical
open Set Filter Topology
open scoped ComplexInnerProductSpace ComplexConjugate
open TorusCauchyLimit (coupling)
open TorusSpacetime (Field)
open TorusCauchy (Data)
open TorusFromData (Evolution)
open TorusEmbedding (project)
open HarmonicJets (Index)
open ClockProbe (Variation Channel)
open TorusTail (smoother)
variable {g : ℝ} {n : ℕ} {T : Slab} {X : Field}

theorem classicalEstimate (wide : T.lo < T.hi) (hg : g ≠ 0) (h : 6 ≤ 2*n)
    (d : Data) (adm : TorusCanonical.constraints (coupling g) d)
    (sol : Evolution (coupling g) d T X) :
    letI := TorusSpinAxes.setup hg
    let B := coupling g
    let C := TorusConcrete.model B h
    let A := ClockLocal.sources h C (TorusCauchyLimit.nonzero hg)
    ∀ Z : ∀ m, ℝ → Modes m, FiniteFlow (2*n) C Z T →
      TorusRealization.Spectral (2*n) (TorusDynamical.lift B h X) Z T →
      ∃ y : Channel → ClockProbe.Path T, Estimates A Z T y ∧ ∀ i j r t,
        r ∈ T.closed → t ∈ T.closed → symplectic 0 ((y i).val r) ((y j).val t) = 0 := by
  let inst := TorusSpinAxes.setup hg
  intro B C A Z flow spec
  have nz := TorusCauchyLimit.nonzero hg
  obtain ⟨L,u,loc⟩ := ClockApprox.fromSolution wide h nz sol
  obtain ⟨y,w,est,cl,hy,hw⟩ := ClockTangent.insertionEstimates h nz sol flow spec
    (loc Z flow spec) (ClockLocal.onlyG h C nz)
  refine ⟨y,est,ClockProbe.isotropic hg adm sol wide
    (pullback flow wide est cl (ClockLocal.tests h hg sol flow spec) ?_ ?_)⟩
  · intro i t ht
    obtain ⟨v,law,initial⟩ := ClockSpatial.reconstruct (profile := TorusCalibration.profile g)
      h hg sol ht (ClockApprox.smoothPulse h wide nz sol u i ht)
    refine ⟨v,ClockTangent.testedVariation h hg sol flow spec v law,?_⟩
    rw [hy i ht,ClockTangent.transportBack,← initial]
    exact (ClockTangent.weakEnergy h nz sol flow spec law ht T.zero).symm
  intro j t ht
  obtain ⟨v,law,initial⟩ := ClockSpatial.reconstruct (profile := TorusCalibration.profile g)
    h hg sol ht (ClockApprox.smoothClock h wide sol j ht)
  refine ⟨v,ClockTangent.testedVariation h hg sol flow spec v law,?_,Or.inr ?_⟩
  · rw [hw j ht,ClockTangent.transportBack,← initial]
    exact (ClockTangent.weakEnergy h nz sol flow spec law ht T.zero).symm
  intro W
  rw [initial]
  exact ClockSource.gaugeLaw h sol ht 1 j.1 j.2 W

end Gravity.ClockExperiment
