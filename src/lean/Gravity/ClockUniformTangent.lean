module
public import Gravity.ClockTangentComparison

/-! Propagator bounds at every even Sobolev order, including zero, for
one sequence of cutoffs on the physical orbit. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockTangent
open TorusModes TorusEmbedding TorusLegendre TorusConsistency
open TorusScheme TorusTail TorusTaylor Filter Set LegendreFlow
open scoped Topology ContDiff
variable (s : ℕ) (C : Coefficients) {U : ℝ → Phase} {T : Slab} {Z : ∀ m, ℝ → Modes m}
open TorusLimit Realization SpinRealization ClockHamilton
open scoped ComplexInnerProductSpace
attribute [local instance] InnerProductSpace.rclikeToReal
variable {profile : TorusScheme.Profile} [TorusScheme.Coding profile] {m : ℕ}
open TorusGraph TorusPrincipal TorusConstitutive TorusRows TorusLinear SpatialEnergy
variable {n p : ℕ} {F : ℝ → Blocks} {L : ℝ → Lower} {t : ℝ}
open TorusRealization TorusDynamical TorusPhysical
open TorusScale (bound cont lipschitz)
open TorusWave (metric principal)
variable {B : ℝ} {V : ℝ → Phase} {A : TorusDensity.Atlas (2*n) C B}

theorem symmetrizer (nz : B ≠ 0) {e : ℝ → TorusMaterial.Chart}
    (h : TorusWaveOrbit.Coefficients T.closed e B)
    {D : ℝ → Op G} (hD : ContinuousOn D T.closed) :
    ∃ (b c : ℝ) (S R : ℝ → Op G), 0 ≤ b ∧ 0 ≤ c ∧
      (∀ t, t ∈ T.closed → TorusStability.Control (S t) (R t)
        (principal (TorusPrincipal.wave (TorusCharacteristics.system (e t) nz))) b c) ∧
      (∀ t, t ∈ T.closed → HasDerivAt S (R t) t) ∧
      ∀ t, t ∈ T.closed → ‖D t‖ + 1 ≤ b := by
  have compact := isCompact_Icc (a := T.lo) (b := T.hi)
  obtain ⟨k,hk⟩ := TorusScale.scale nz h compact ⟨0,T.zero⟩
  have se := TorusWaveOrbit.metricSmooth nz h k
  have sa := TorusWaveOrbit.principalSmooth nz h
  have sf := TorusWaveOrbit.fluxSmooth nz h k
  have ht := TorusScale.speed se
  have prod := eventually_all.mpr fun i => lipschitz compact (sf i)
  obtain ⟨c,hc,hs,hf⟩ := ((eventually_ge_atTop (0:ℝ)).and
    ((lipschitz compact se).and prod)).exists
  have lim := eventually_all.mpr fun i =>
    eventually_ge_atTop (TorusKernel.moment (TorusKernel.derivativeSymbol i) * c)
  have pr := eventually_all.mpr fun i => bound compact (cont (sa i))
  obtain ⟨r,hr⟩ := (bound compact hD).exists
  obtain ⟨b,hb,sb,tb,ab,mb,rb⟩ := ((eventually_ge_atTop (0:ℝ)).and
    ((bound compact (cont se)).and ((bound compact ht.1).and (pr.and
      (lim.and (eventually_ge_atTop (r+1))))))).exists
  exact ⟨b,c,_,_,hb,hc,fun t u => by
    obtain ⟨ell,p⟩ := hk t u
    exact ⟨sb t u,tb t u,fun i => ab i t u,hs t u,fun i => hf i t u,mb,
      TorusWave.symmetric _ p,TorusWave.positive _ p,TorusWave.principalSym _ p⟩,
    ht.2,fun t u => (add_le_add_left (hr t u) 1).trans rb⟩

theorem orders (hs : 3 ≤ 2*n) (loc : TorusLocalAtlas.Local hs A) (nz : B ≠ 0)
    (ref : Reference (2*n) C A U V T)
    (sm : TorusFamilies.Smooth T.closed (TorusLocalAtlas.samples hs C U))
    (tr : FiniteFlow (2*n) C Z T) (rates : Spectral (2*n) U Z T) (p : ℕ) :
    ∃ b c : ℝ, 0 ≤ b ∧ 0 ≤ c ∧ ∀ᶠ m in atTop, Stable (2*p)
      (linearization (restricted (resolution (2*n) C) m) (Z m)) T b c := by
  let W := TorusLocalAtlas.frames loc (U 0).fst (ref.regular 0 T.zero)
  have h := TorusLocalAtlas.coefficients loc W ref sm
  have r := TorusLocalAtlas.identify loc W nz ref
  have a := TorusSecond.constitutive nz h
  have cont := TorusConstitutive.smoothRemainder p a
  obtain ⟨b,c,S,R,hb,hc,ctrl,ds,op⟩ := symmetrizer nz (TorusSecond.smooth h)
    (fun _ ht => (cont.time ht).continuousAt.continuousWithinAt)
  refine ⟨b,c,hb,hc,?_⟩
  filter_upwards [tr,eventually_gt_atTop 0,close _ C rates ref.data ref.continuous
    (TorusFrozen.interiorPath _ C nz ref) (allowance (2*n) (2*p))] with m sol hm small
  refine ⟨S,R,_,ctrl,ds,?_⟩
  intro t ht x
  have reg := TorusDensity.regular A nz (ref.regular t ht)
  have law := TorusLagrangian.rows _ reg (select W (U t)) nz (r t ht)
  have var := TorusConstitutive.variation n a ht C _ law
    (fun v => TorusLagrangian.spaceRow _ _ (r t ht) v (law v))
  exact principalError C hm ht a (sol t ht).1 reg var (TorusCharacteristics.cone _ _)
    (small t ht) (op t ht) x
open TorusFromData (Evolution)
open TorusSpacetime (Field)
open TorusCauchy (Data)

theorem physicalOrders (h : 6 ≤ 2*n) (nz : B ≠ 0) {D : Data} {X : Field}
    (sol : Evolution B D T X)
    (tr : FiniteFlow (2*n) (TorusConcrete.model B h) Z T)
    (rates : Spectral (2*n) (TorusDynamical.lift B h X) Z T) (p : ℕ) :
    ∃ b c : ℝ, 0 ≤ b ∧ 0 ≤ c ∧ ∀ᶠ m in atTop, Stable (2*p)
      (linearization (restricted (resolution (2*n) (TorusConcrete.model B h)) m) (Z m)) T b c := by
  obtain ⟨I,N,β,hi,j,u,a,_,eq⟩ := sol
  obtain ⟨J,o,k,w,f⟩ := TorusADMOpen.extend hi j ((TorusPointwise.equivalence I X).mp u) a
  have d : TorusEuler.regular J X := fun r b y => TorusADM.chart (f r b y)
  have l := TorusCoefficients.order h
  obtain ⟨ref,sm⟩ := TorusEuler.reference B h nz o k w d
    (fun t ht => TorusWeakForm.weak l B o w d (k ht) (eq t ht))
  exact orders _ l (TorusConcrete.generated h nz) nz ref sm tr rates p

theorem physicalTransport (h : 6 ≤ 2*n) (nz : B ≠ 0) {D : Data} {X : Field}
    (sol : Evolution B D T X)
    (tr : FiniteFlow (2*n) (TorusConcrete.model B h) Z T)
    (rates : Spectral (2*n) (TorusDynamical.lift B h X) Z T) (p : ℕ) :
    let H := restricted (resolution (2*n) (TorusConcrete.model B h))
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ m in atTop, ∀ F : ClockLinearODE.Flow T (linearization (H m) (Z m)),
      ∀ t, t ∈ T.closed → ∀ x, ‖embed (2*p) m (F.fwd t x)‖ ≤ K * ‖embed (2*p) m x‖ ∧
        ‖embed (2*p) m (F.back t x)‖ ≤ K * ‖embed (2*p) m x‖ := by
  obtain ⟨b,c,hb,hc,st⟩ := physicalOrders h nz sol tr rates p
  refine ⟨Real.sqrt b * factor b c T,by unfold factor; positivity,?_⟩
  filter_upwards [st,eventually_gt_atTop 0] with m hst hm
  intro F t ht x
  constructor
  · simpa only [ClockLinearODE.Flow.between,F.start] using!
      transport _ hm hb hc hst F x T.zero ht
  · simpa only [ClockLinearODE.Flow.between,F.init] using!
      transport _ hm hb hc hst F x ht T.zero
end Gravity.ClockTangent
