module
public import Gravity.ClockObservables

/-! Fix the states before choosing the spatial Sobolev index.
The same squeezed states recover both components of phase space. -/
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


theorem quantumLimit (hg : g ≠ 0) (h : 6 ≤ 2*n) (d : Data)
    (adm : TorusCanonical.constraints (coupling g) d)
    (sol : Evolution (coupling g) d T X) :
    letI := TorusSpinAxes.setup hg
    let B := coupling g
    let D := device (2*n) (TorusConcrete.model B h)
    let init := fun m => project (2*n) m (TorusPreparation.initial B h d)
    let W := ClockBall.experiment h (TorusCauchyLimit.nonzero hg) D init
    ∃ u : ∀ m, ClockPackets.Family (Spin m),
      (∀ m, ClockBoson.prepared (W m) (u m)) ∧
      (∀ m J t, ‖ClockDecode.evolved (W m) (u m) J t‖ = 1) ∧
      ∀ r : ℕ, ∃ Y : ℝ → Phase,
        (∀ t ∈ T.closed, smoother r (Y t) = smoother (2*n) (lift B h X t)) ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ᶠ J in atTop, ∀ t ∈ T.closed,
        ‖TorusEmbedding.embed r m (ClockDecode.decode (D m) (W m) (u m) J t) - Y t‖ < ε ∧
        dist (observed D W h u m J t) (X t) < ε ∧
        ∀ p ∈ ClockBall.unitBall, information (W m) (u m) J t p < ε := by
  let inst := TorusSpinAxes.setup hg
  obtain ⟨u,prep,one,q⟩ := allClocks hg h d adm sol
  obtain ⟨_,_,_,_,run⟩ := TorusTheorem.realization hg n h
  obtain ⟨I,N,β,i,j,v,a,l,e⟩ := sol
  obtain ⟨Z,start,_,_,dyn,_⟩ := run d adm X I T N β i j v a l e
  intro B D init W
  refine ⟨u,prep,one,fun r => ?_⟩
  obtain ⟨Y,eq,rapid,_⟩ := dyn.allOrders r
  refine ⟨Y,eq,fun ε he => ?_⟩
  filter_upwards [dyn.finite, TorusOrders.uniform rapid _ (half_pos he),q ε he]
    with m tr near qm
  have aligned : Aligned (D m) (W m) (Z m 0) := by
    rw [start]
    apply ClockBall.aligned
    rw [← show Z m 0 = init m from start m]
    exact TorusScheme.regular _ _ _ _ (tr 0 T.zero).1
  have recov := ClockDecode.reconstruct (D m) (W m) tr
    ((resolution (2*n) (TorusConcrete.model B h)).regular m)
    ((resolution (2*n) (TorusConcrete.model B h)).smooth m)
    aligned (prep m) (TorusEmbedding.embed r m) (half_pos he)
  filter_upwards [recov,qm] with J field pulse t ht
  refine ⟨(norm_sub_le_norm_sub_add_norm_sub _ (TorusEmbedding.embed r m (Z m t)) _).trans_lt
    ((add_lt_add (field t ht) (near t ht)).trans_eq (add_halves _)),
    (pulse t ht).1,fun p hp => ?_⟩
  rw [quantum]
  exact (pulse t ht).2 p hp

end Gravity.ClockExperiment
