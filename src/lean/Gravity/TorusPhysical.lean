module
public import Gravity.TorusScale
public import Gravity.TorusFrozen

/-! Construct the frozen linearization along the reference path
from the tetrad of the density atlas. The remaining differential
identities concern the unfiltered action and Sobolev coordinates. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusPhysical
variable {profile : TorusScheme.Profile} [TorusScheme.Coding profile]
open TorusModes TorusEmbedding TorusLegendre TorusStability TorusLimit TorusScheme
open TorusRealization TorusGraph TorusPrincipal SpatialEnergy TorusMaterial
open Realization SpinRealization Filter Set
open TorusScale (lipschitz bound cont scale)

variable {s : ℕ} {C : Coefficients} {B : ℝ} {T : Slab}
  {A : TorusDensity.Atlas s C B} {U V : ℝ → Phase}

structure Frames (A : TorusDensity.Atlas s C B) where
  base : H
  inside : base ∈ A.region
  basis : ∀ q ∈ A.region, Continuous fun z => (A.tetrad q z).E
  coframe : ∀ q ∈ A.region, Continuous fun z => (A.tetrad q z).R

def atPosition (F : Frames A) (q : H) (hq : q ∈ A.region) : Chart where
  e := A.tetrad q
  basis := F.basis q hq
  coframe := F.coframe q hq
  timelike := (A.read q hq).time

def select (F : Frames A) (y : Phase) : Chart := by
  classical
  exact if h : y.fst ∈ A.region then atPosition F y.fst h else atPosition F F.base F.inside

theorem selected (F : Frames A) {y : Phase} (h : y.fst ∈ A.region) :
    (select F y).e = A.tetrad y.fst := by
  rw [select,dite_eq_left h]
  rfl

def blocks (F : Frames A) (hB : B ≠ 0) (y : Phase) :=
  TorusCharacteristics.system (select F y) hB

def coefficients (F : Frames A) (hB : B ≠ 0) (k : ℝ) : WaveData where
  velocity y := (blocks F hB y).D
  shift y := (blocks F hB y).shift
  q y := (blocks F hB y).q
  scale := k

structure Differential (F : Frames A) (hB : B ≠ 0) (U : ℝ → Phase)
    (P : ℝ → TorusFlux.Data) (J : ℝ → Correction) (T : Slab) : Prop where
  smooth : TorusWaveOrbit.Coefficients T.closed (fun t => select F (U t)) B
  variation : ∀ t, t ∈ T.closed → TorusFlux.Variation s C (P t) (U t)
  weights : ∀ t, t ∈ T.closed → Matches (blocks F hB (U t)) (P t) (J t)
  continuous : ContinuousOn (fun t => remainder (P t) (J t)) T.closed

theorem linearization {F : Frames A} {hB : B ≠ 0} {P : ℝ → TorusFlux.Data} {J : ℝ → Correction}
    (ref : Reference s C A U V T) (h : Differential F hB U P J T) :
    ∃ (b c : ℝ) (N : WaveData) (R : ℝ → Op G), 0 ≤ b ∧ 0 ≤ c ∧
      TorusFrozen.Linearization s C N U R T b c := by
  have compact := isCompact_Icc (a := T.lo) (b := T.hi)
  obtain ⟨k,hk⟩ := scale hB h.smooth compact ⟨0,T.zero⟩
  have se := TorusWaveOrbit.metricSmooth hB h.smooth k
  have sa := TorusWaveOrbit.principalSmooth hB h.smooth
  have sf := TorusWaveOrbit.fluxSmooth hB h.smooth k
  have ht := TorusScale.speed se
  have prod := eventually_all.mpr fun i => lipschitz compact (sf i)
  obtain ⟨c,hc,hs,hf⟩ := ((eventually_ge_atTop (0:ℝ)).and
    ((lipschitz compact se).and prod)).exists
  have lim := eventually_all.mpr fun i =>
    eventually_ge_atTop (TorusKernel.moment (TorusKernel.derivativeSymbol i) * c)
  have principal := eventually_all.mpr fun i => bound compact (cont (sa i))
  obtain ⟨r,hr⟩ := (bound compact h.continuous).exists
  obtain ⟨b,hb,sb,tb,ab,mb,rb⟩ := ((eventually_ge_atTop (0:ℝ)).and
    ((bound compact (cont se)).and ((bound compact ht.1).and (principal.and
      (lim.and (eventually_ge_atTop (r+1))))))).exists
  let N := coefficients F hB k
  refine ⟨b,c,N,deriv (fun t => (matrices N).S (U t)),hb,hc,?_,?_,?_,?_,?_,?_,?_,mb,?_⟩
  · exact fun t ht' => ht.2 t ht'
  · exact fun t ht' => hk t ht'
  · exact fun t ht' => sb t ht'
  · exact fun t ht' => tb t ht'
  · exact fun t ht' i => ab i t ht'
  · exact fun t ht' => hs t ht'
  · exact fun t ht' i => hf i t ht'
  intro t ht'
  exact ⟨remainder (P t) (J t), (add_le_add_left (hr t ht') 1).trans rb,
    TorusPrincipal.hessian (blocks F hB (U t)) _ _ s C
      (TorusDensity.regular A hB (ref.regular t ht')) (TorusCharacteristics.cone _ _)
      (h.variation t ht') (h.weights t ht')⟩

open GaugeVariation
open LocalVariation (path)

/-- Conditional on the action variations and geometric data. The
principal symbol, symmetrizer, energy scale, Hessian representation
and all uniform operator bounds are derived in this theorem. -/
theorem realization (s : ℕ) (C : Coefficients) {Y α : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {B g : ℝ}
    (A : TorusDensity.Atlas s C B) (frames : α → LocalVariation.Input (system s C) B)
    (base : α) (unit : 2*B*g^2 = 1) :
    ∃ D : ∀ m, Apparatus s C m, (∀ m, SpinDecode.Observables (D m)) ∧
    (∀ m, 0 < m → TorusMeasurement.Logical (D m)) ∧
    ∀ (U V : ℝ → Phase) (T : Slab) (F : Frames A) (P : ℝ → TorusFlux.Data)
      (J : ℝ → Correction) (hB : B ≠ 0),
    T.lo < T.hi → Reference s C A U V T → Differential F hB U P J T →
    (∀ a t, t ∈ T.core → U t ∈ (frames a).region) →
    Geometry (path (frames base) U V) (fun a => path (frames a) U V) T →
    Reduction Y (path (frames base) U V) T → HarmonicInitial.Data (path (frames base) U V) g →
    ∃ Z : ∀ m, ℝ → Modes m, (∀ m, Z m 0 = project s m (U 0)) ∧
      (∀ᶠ m in atTop, Trajectory (chart m) (domain (system s C) s m)
        (restricted (resolution s C) m) (Z m) T ∧
        Trajectory (chart m) (domain (system s C) s m)
        (TorusDensity.hamiltonianAt s B A.tetrad m) (Z m) T ∧
        ∀ t, t ∈ T.closed → SpinChart.Represents (chart m) (D m).o (D m).f
          (TorusDensity.hamiltonianAt s B A.tetrad m) (Z m t)) ∧
      Spectral s U Z T ∧ Joint s C D Z U T ∧ TorusOrders.All D U Z T ∧
      EinsteinLimit.Limit (resolution s C) D Z U V T (frames base) g ∧
      ∀ t, t ∈ T.closed → ScalarExperiment.Recovery (resolution s C) D Z t (U t) := by
  obtain ⟨D,obs,logical,limit⟩ := TorusFrozen.realization s C (Y := Y) A frames base unit
  refine ⟨D,obs,logical,?_⟩
  intro U V T F P J hB pt ref d
  obtain ⟨b,c,N,R,hb,hc,lin⟩ := linearization ref d
  exact limit U V T b c N R pt hb hc ref lin

end Gravity.TorusPhysical
