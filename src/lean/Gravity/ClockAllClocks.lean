module
public import Gravity.ClockBallSuppression
public import Gravity.ClockInstantIsotropy

/-! A common family of pure initial states for the decoded spacetime
and both pulses, uniformly over time and the full H⁶ test ball. -/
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

/-- At each cutoff the large-replica construction gives unit vectors on a
tail. Fill any missing initial terms with the reference product state. -/
theorem unitFamily {σ ι P : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι]
    [TopologicalSpace P] (W : ClockBoson.Device σ ι P) {v : ClockPackets.Family σ}
    (a : ClockBoson.prepared W v) :
    ∃ u : ClockPackets.Family σ, ClockBoson.prepared W u ∧
      (∀ J t, ‖evolved W u J t‖ = 1) ∧
      ∀ᶠ J in atTop, ∀ t p, ClockBoson.signal W u J t p = ClockBoson.signal W v J t p := by
  classical
  let u : ClockPackets.Family σ := fun k =>
    if ‖v k‖ = 1 then v k else power ClockPackets.reference k
  have one (k : ℕ) : ‖u k‖ = 1 := by
    unfold u
    split
    · assumption
    exact normalized (show ‖(ClockPackets.reference : ClockPackets.One σ)‖ = 1 by
      simp [ClockPackets.reference]) _
  have eq : ∀ᶠ J in atTop, u (W.n*J) = v (W.n*J) := by
    filter_upwards [a.1] with J i
    simp only [u,i,ite_true]
  refine ⟨u,⟨Eventually.of_forall fun _ => one _,a.2.congr' ?_⟩,?_,?_⟩
  · filter_upwards [eq] with J i
    rw [i]
  · intro J t
    unfold evolved
    rw [isometry (generatorSkew (SpinRows.hermitian W.self _) W.H W.realH _),one]
  filter_upwards [eq] with J i t p
  simp only [ClockBoson.signal,ClockPackets.measured,i]

theorem allClocks (hg : g ≠ 0) (h : 6 ≤ 2*n)
    (d : Data) (adm : TorusCanonical.constraints (coupling g) d)
    (sol : Evolution (coupling g) d T X) :
    letI := TorusSpinAxes.setup hg
    let B := coupling g
    let D := device (2*n) (TorusConcrete.model B h)
    let init := fun m => project (2*n) m (TorusPreparation.initial B h d)
    let W := ClockBall.experiment h (TorusCauchyLimit.nonzero hg) D init
    ∃ u : ∀ m, ClockPackets.Family (Spin m),
      (∀ m, ClockBoson.prepared (W m) (u m)) ∧
      (∀ m J t, ‖ClockDecode.evolved (W m) (u m) J t‖ = 1) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ᶠ J in atTop, ∀ t ∈ T.closed,
        dist (observed D W h u m J t) (X t) < ε ∧
        ∀ r ∈ ClockBall.unitBall, 4 * ClockBoson.signal (W m) (u m) J t r ^ 2 < ε := by
  let inst := TorusSpinAxes.setup hg
  obtain ⟨_,_,_,_,realize⟩ := TorusTheorem.realization hg n h
  obtain ⟨I,N,β,i,j,v,a,r,eq⟩ := id sol
  obtain ⟨Z,start,_,_,dyn,_⟩ := realize d adm X I T N β i j v a r eq
  intro B D init W
  have nz := TorusCauchyLimit.nonzero hg
  obtain ⟨y,b,k⟩ := compactEstimate hg h d adm sol Z dyn.finite dyn.spectral
  obtain ⟨v₀,a₀,q⟩ := ClockBall.suppression h nz D dyn.finite start b k
  choose u prep one same using fun m => unitFamily (W m) (a₀ m)
  have aligned : ∀ᶠ m in atTop, Aligned (D m) (W m) (init m) := by
    filter_upwards [dyn.finite] with m hm
    apply ClockBall.aligned
    rw [← show Z m 0 = init m from start m]
    exact TorusScheme.regular _ _ _ _ (hm 0 T.zero).1
  have c := ClockDecode.physical hg h d adm sol W aligned u prep
  refine ⟨u,prep,one,fun ε he => ?_⟩
  filter_upwards [q ε he,c ε he] with m qm cm
  filter_upwards [qm,cm,same m] with J qJ cJ e t ht
  exact ⟨cJ t ht,fun r hr => by rw [e]; exact qJ t ht r hr⟩

end Gravity.ClockExperiment
