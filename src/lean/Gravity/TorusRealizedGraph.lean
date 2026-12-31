module
public import Gravity.TorusPhysicalMomentum

/-! A common apparatus on any prescribed compact regular range
and, in particular, on the compact image of the solution. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusRealizedGraph
variable {profile : TorusScheme.Profile} [TorusScheme.Coding profile]
open TorusDynamical TorusModes TorusRecovery TorusInstrument
open TorusSpacetime (Field)
open TorusParseval (Torus)
open TorusADM (Shift)
open TorusCoefficients (order)
open TorusLimit (Apparatus)
open TorusLegendre (Coefficients)
open GraphPeriodic GraphApparatus GraphStencil Filter Set
open scoped Matrix.Norms.Operator
open scoped Matrix Topology

variable {s : ℕ} {C : Coefficients} (hs : 3 ≤ s) (B : ℝ)

def Setup (D : ∀ m, Apparatus s C m) :=
  ∀ K : Set Phase, IsCompact K → (∀ x ∈ K, TorusSiteRead.regular hs x) →
    ∃ F, Covers hs F K ∧ ∀ z, ∃ u : Settings, ∃ R : Readers,
    ∀ᶠ n in atTop, Configured hs B D K F z n (u n) (R n)

def Output (D : ∀ m, Apparatus s C m) (init : ∀ m, Modes m)
    (U : ℝ → Phase) (T : Slab) :=
  ∃ F : Stencil, ∀ z : Torus, ∃ u : Settings, ∃ R : Readers,
    ∀ t, t ∈ T.closed → TorusObservation.Result hs B D init (U t) t F z u R

def Physical (U : ℝ → Phase) (X : Field) (N : ℝ → Torus → ℝ) (t : ℝ) :=
  ∀ z : Torus,
    TorusHamiltonian.metric hs (U t) z = spacetime X t z ∧
    TorusSiteRead.pi hs B (U t) z =
      GraphSites.pairs (TorusPhysicalMomentum.adm B (N t z) (TorusSpacetime.jet X t z))

variable {hs B} {D : ∀ m, Apparatus s C m} {U : ℝ → Phase} {T : Slab}
  {X : Field} {I : Set ℝ} {N : ℝ → Torus → ℝ} {β : ℝ → Torus → Shift}

theorem useSetup (a : Setup hs B D) {Z : ∀ m, ℝ → Modes m} {init : ∀ m, Modes m}
    (b : ∀ m, Z m 0 = init m)
    (f : FiniteFlow s C Z T) (p : TorusRealization.Spectral s U Z T)
    (k : ContinuousOn U T.closed)
    (r : ∀ t, t ∈ T.closed → TorusSiteRead.regular hs (U t)) : Output hs B D init U T := by
  let K := U '' T.closed
  have reg : ∀ x ∈ K, TorusSiteRead.regular hs x := by
    rintro _ ⟨t,ht,rfl⟩
    exact r t ht
  obtain ⟨F,c,o⟩ := a K (isCompact_Icc.image_of_continuousOn k) reg
  refine ⟨F,fun z => ?_⟩
  obtain ⟨u,R,y⟩ := o z
  refine ⟨u,R,fun t ht => ?_⟩
  have d : (fun m => Z m 0) = init := funext b
  rw [← d]
  exact TorusObservation.measured hs B y c f p ht (mem_image_of_mem U ht) (r t ht)

theorem regular (h : 6 ≤ s) (u : TorusSpacetime.Smooth I X) (a : SplitField I X N β)
    (B : ℝ) (t : ℝ) (m : t ∈ I) : TorusSiteRead.regular (order h) (lift B h X t) := by
  intro z
  rw [TorusPhysicalMomentum.metric h u m]
  exact ⟨_,_,a _ m z⟩

theorem continuous (h : 6 ≤ s) (u : TorusSpacetime.Smooth I X) (a : SplitField I X N β)
    (B : ℝ) : ContinuousOn (lift B h X) I := by
  have r : TorusEuler.regular I X := fun t ht z => TorusADM.chart (a t ht z)
  have m := TorusSpacetime.smoothState u s
  exact TorusRegularPath.joined m (TorusMomentumPath.smooth h B m fun _ ht =>
    TorusEuler.inside h u r ht)

theorem physical (h : 6 ≤ s) {κ : ℝ} (cal : 2 * B * κ = 1)
    (hi : IsOpen I) (j : T.closed ⊆ I)
    (u : TorusSpacetime.Smooth I X) (a : SplitField I X N β)
    (init : TorusPropagation.harmonic X)
    (con : TorusEinstein.constraints κ X (N 0) (β 0))
    (eq : ∀ t, t ∈ T.closed → TorusFirstVariation.equation B X t)
    (t : ℝ) (ht : t ∈ T.closed) : Physical (order h) B (lift B h X) X N t := by
  have nz : B ≠ 0 := by intro e; simp [e] at cal
  have r : TorusEuler.regular I X := fun r hr z => TorusADM.chart (a r hr z)
  have e (y) (hy : y ∈ T.closed) := TorusFieldLimit.derive hi u a (j (hy)) (eq y hy)
  have l := TorusPropagation.propagate cal (TorusBianchi.region hi u a) j a e init con t ht
  have m := j ht
  intro z
  refine ⟨TorusPhysicalMomentum.metric h u m B z,
    TorusPhysicalMomentum.site h nz hi u r m z (a t m z) ?_⟩
  exact funext fun i => congrArg Prod.fst (l z i)

end Gravity.TorusRealizedGraph
