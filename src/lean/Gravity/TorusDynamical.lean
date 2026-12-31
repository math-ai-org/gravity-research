module
public import Gravity.TorusWeakForm

/-! The dynamical part of the realization does not require metric
variations, constraint propagation or a measurement model. Fix one
device for each resolution, then quantify over smooth solutions. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusDynamical
variable {profile : TorusScheme.Profile} [TorusScheme.Coding profile]
open TorusModes TorusLegendre TorusEmbedding TorusRealization TorusScheme TorusLimit
open Realization SpinContinuum SpinRealization Filter Set
open scoped ContDiff Topology

variable (s : ℕ) (C : Coefficients)

def device (m : ℕ) : Apparatus s C m :=
  let S := resolution s C
  Classical.choice (SpinContinuum.construct (S.C m) (S.inverse m) (S.compact m)
    (S.regular m) (S.smooth m))

theorem observables (m : ℕ) : SpinDecode.Observables (device s C m) :=
  let S := resolution s C
  SpinDecode.observables _ (rowPos m) (S.inverse m) (S.compact m) (S.regular m) (S.smooth m)

variable {s : ℕ} {C : Coefficients} {B : ℝ} {T : Slab} {A : TorusDensity.Atlas s C B}
  {U V : ℝ → Phase} {Z : ∀ m, ℝ → Modes m}

def Fixed (D : ∀ m, Apparatus s C m) (Z : ∀ m, ℝ → Modes m) (T : Slab) :=
  ∀ᶠ m in atTop, ∀ L : Modes m →L[ℝ] ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ J : ℕ in atTop,
    ∀ t, t ∈ T.closed → discrepancy (D m) J (Z m) L (L (Z m t)) t < ε

def FiniteFlow (s : ℕ) (C : Coefficients) (Z : ∀ m, ℝ → Modes m) (T : Slab) :=
  ∀ᶠ m in atTop, Trajectory (chart m) (domain (system s C) s m)
    (restricted (resolution s C) m) (Z m) T

theorem fixed (D : ∀ m, Apparatus s C m) (tr : FiniteFlow s C Z T) :
    Fixed D Z T := by
  let S := resolution s C
  filter_upwards [tr] with m hm
  intro L ε hε
  filter_upwards [SpinContinuum.compare (D m) (rowPos m) (S.regular m) (S.smooth m) hm L hε]
    with J hJ
  intro t ht
  simpa only [sub_self,abs_zero,add_zero] using hJ t ht (L (Z m t))

theorem paths {n : ℕ} {A : TorusDensity.Atlas (2*n) C B}
    (hs : 3 ≤ 2*n) (L : TorusLocalAtlas.Local hs A) (nz : B ≠ 0)
    (ref : Reference (2*n) C A U V T)
    (sm : TorusFamilies.Smooth T.closed (TorusLocalAtlas.samples hs C U)) :
    ∃ Z : ∀ m, ℝ → Modes m, (∀ m, Z m 0 = project (2*n) m (U 0)) ∧
      FiniteFlow (2*n) C Z T ∧ Spectral (2*n) U Z T := by
  let F := TorusLocalAtlas.frames L (U 0).fst (ref.regular 0 T.zero)
  obtain ⟨P,J,d⟩ := TorusSecond.differential F nz ref
    (TorusLocalAtlas.coefficients L F ref sm) (TorusLocalAtlas.identify L F nz ref)
  obtain ⟨b,c,N,R,hb,hc,lin⟩ := TorusPhysical.linearization ref d
  obtain ⟨Z,_,_,_,_,start,_,tr,_,spec⟩ :=
    TorusFrozen.trajectories (2*n) C nz hb hc ref lin
  exact ⟨Z,start,tr.mono (fun _ h => h.1),spec⟩


structure Result (s : ℕ) (C : Coefficients) (B : ℝ) (A : TorusDensity.Atlas s C B)
    (D : ∀ m, Apparatus s C m) (U : ℝ → Phase) (Z : ∀ m, ℝ → Modes m) (T : Slab) : Prop where
  initial : ∀ m, Z m 0 = project s m (U 0)
  finite : FiniteFlow s C Z T
  physical : ∀ᶠ m in atTop,
    Trajectory (chart m) (domain (system s C) s m)
      (TorusDensity.hamiltonianAt s B A.tetrad m) (Z m) T ∧
    ∀ t, t ∈ T.closed → SpinChart.Represents (chart m) (D m).o (D m).f
      (TorusDensity.hamiltonianAt s B A.tetrad m) (Z m t)
  copies : Fixed D Z T
  spectral : Spectral s U Z T
  joint : Joint s C D Z U T
  allOrders : TorusOrders.All D U Z T
  pulse : ∀ t, t ∈ T.closed → PulseLimit.Tests (resolution s C) D Z t (U t)


theorem result (D : ∀ m, Apparatus s C m) (nz : B ≠ 0) (ref : Reference s C A U V T)
    (start : ∀ m, Z m 0 = project s m (U 0)) (tr : FiniteFlow s C Z T)
    (spec : Spectral s U Z T) : Result s C B A D U Z T := by
  have uniform := TorusOrders.uniform spec
  have joint := TorusDecode.joint (s := s) (v := velocity C) (l := action s C) D tr uniform
  have close (t : ℝ) (ht : t ∈ T.closed) :
      Tendsto (fun m => embed s m (Z m t)) atTop (𝓝 (U t)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [uniform ε hε] with m h
    rw [dist_eq_norm]
    exact h t ht
  have tests (t : ℝ) (ht : t ∈ T.closed) := PulseLimit.tests (resolution s C) D Z
    (x := U t) ht tr (close t ht)
  refine ⟨start,tr,?_,fixed D tr,spec,joint,TorusOrders.joint ref.data spec tr joint,tests⟩
  · filter_upwards [tr,TorusDensity.eventuallyInside A (Z := Z) ref.continuous ref.regular
      uniform] with m h inside
    exact TorusRealization.identify s C A nz (D m) h inside

def lift (B : ℝ) (hs : 6 ≤ s) (X : TorusSpacetime.Field) :=
  TorusMomentumPath.phase B hs (TorusSpacetime.state s X)

/-- The inputs are a smooth spacetime field solving the local
gauge-fixed Euler–Lagrange equation on the regular metric chart.
Neither the Einstein equations nor constraints enter the two limits. -/
theorem realization (n : ℕ) (hs : 6 ≤ 2*n) (nz : B ≠ 0) :
    let C := TorusConcrete.model B hs
    let D := device (2*n) C
    (∀ m, SpinDecode.Observables (D m)) ∧
    (∀ m, 0 < m → TorusMeasurement.Logical (D m)) ∧
    ∀ (X : TorusSpacetime.Field) (I : Set ℝ) (T : Slab), IsOpen I → T.closed ⊆ I →
    TorusSpacetime.Smooth I X → TorusEuler.regular I X →
    (∀ t, t ∈ T.closed → TorusFirstVariation.equation B X t) →
    ∃ Z : ∀ m, ℝ → Modes m, Result (2*n) C B (TorusConcrete.atlas hs nz)
      D (lift B hs X) Z T := by
  refine ⟨observables _ _,fun m hm => TorusMeasurement.logical hm _,?_⟩
  intro X I T hI J h d eq
  have l := TorusCoefficients.order hs
  obtain ⟨ref,sm⟩ := TorusEuler.reference B hs nz hI J h d
    (fun t ht => TorusWeakForm.weak l B hI h d (J ht) (eq t ht))
  obtain ⟨Z,start,tr,spec⟩ := paths l (TorusConcrete.generated hs nz) nz ref sm
  exact ⟨Z,result _ nz ref start tr spec⟩
end Gravity.TorusDynamical
