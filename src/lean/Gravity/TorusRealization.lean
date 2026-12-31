module
public import Gravity.TorusOrders
public import Gravity.TorusJacobian
public import Gravity.TorusDensity
public import Gravity.TorusMeasurement
public import Gravity.HarmonicInitial

/-! One trajectory family and one sequence of devices for all polynomial
orders in the cutoff. The smooth reference is for the gauge-fixed
Hamiltonian and is tested only against finite Fourier polynomials.
The coefficient and geometric hypotheses are explicit. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusRealization
variable {profile : TorusScheme.Profile} [TorusScheme.Coding profile]
open TorusModes TorusEmbedding TorusLegendre TorusStability TorusConsistency TorusLimit
open TorusScheme SpinRealization Realization GaugeVariation Filter Set
open LocalVariation (path)
open scoped Topology

variable (s : ℕ) (C : Coefficients) (M : Matrices)
  {U V : ℝ → Phase} {T : Slab} {ρ b c B : ℝ} {A : TorusDensity.Atlas s C B}

/-- The smoothness assumed of the gauge-fixed evolution in Theorem 1.1.
No constraint equation or finite evolution occurs here. -/
structure Reference (A : TorusDensity.Atlas s C B) (U V : ℝ → Phase) (T : Slab) : Prop where
  continuous : ContinuousOn U T.closed
  velocity : ContinuousOn V (TimeTest.interiorTime T)
  derivative : ∀ t, t ∈ T.closed → HasDerivAt U (V t) t
  regular : ∀ t, t ∈ T.closed → (U t).fst ∈ A.region
  data : ∀ n, Bounded U T n
  speed : ∀ n, Bounded V T n
  gaugeFlow : ∀ t, t ∈ T.closed → ∀ m w, symplectic s (V t) (embed s m w) =
    dH s C (U t) (embed s m w)

def LocalBounds (U : ℝ → Phase) (T : Slab) (ρ b c : ℝ) :=
  ∀ᶠ m in atTop, ∀ t, t ∈ T.closed → ∀ z : Modes m, ‖embed s m z - U t‖ ≤ ρ →
    Point s C M m (embed s m z) (U t) b c

theorem prepare (nz : B ≠ 0) (ref : Reference s C A U V T)
    (localBounds : LocalBounds s C M U T ρ b c) {r : ℕ} (hr : 0 < r) :
    ∃ K : ℝ, ∃ y : Phase, 0 ≤ K ∧ U 0 = TorusTail.smoother r y ∧
      Tests s C M U V T ρ b c K r := by
  obtain ⟨_,_,high⟩ := ref.data r
  obtain ⟨y,e,_⟩ := high 0 T.zero
  obtain ⟨K,hk,est⟩ := consistency s C hr ref.continuous
    (fun t ht => TorusDensity.regular A nz (ref.regular t ht))
    (fun t ht => finiteTests s C (ref.gaugeFlow t ht)) (ref.data _) (ref.speed _)
  refine ⟨K,y,hk,e,?_⟩
  filter_upwards [est,localBounds] with m h g
  exact fun t ht => ⟨h t ht,g t ht⟩

def Spectral (U : ℝ → Phase) (Z : ∀ m, ℝ → Modes m) (T : Slab) :=
  TorusOrders.Rapid s U Z T

theorem allOrders (nz : B ≠ 0) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ref : Reference s C A U V T) (localBounds : LocalBounds s C M U T ρ b c)
    {Z : ∀ m, ℝ → Modes m} (start : ∀ m, Z m 0 = project s m (U 0))
    (traj : ∀ᶠ m in atTop, Trajectory (chart m) (domain (system s C) s m)
      (restricted (resolution s C) m) (Z m) T ∧ ∀ t, t ∈ T.closed → ‖embed s m (Z m t) - U t‖ ≤ ρ) :
    Spectral s U Z T := by
  intro r hr
  obtain ⟨K,y,hk,init,tests⟩ := prepare s C M nz ref localBounds hr
  have hu := TorusGradient.unitPos
  refine ⟨(TorusGradient.unit^r)⁻¹ * size b K y * scaleFactor b c T,
    by unfold size scaleFactor; positivity,?_⟩
  have est := stability s C M (MeasureTheory.Measure.dirac (0:ℝ))
    hb hk ref.derivative init tests
  have h₁ : 0 ≤ TorusStability.cost c := mul_nonneg (TorusKernel.momentPos _) hc
  have h₂ : 0 ≤ 2*TorusGradient.unit := by positivity
  filter_upwards [eventually_gt_atTop 0,traj,est] with m hm pair data
  obtain ⟨A,R,w,hδ,e₀,e⟩ := data T Set.Subset.rfl (Z m) (start m) pair.1 pair.2
  intro t ht
  have bound := SpatialEnergy.uniformWitness (by exact_mod_cast hm : (0:ℝ) < m)
    hb h₁ h₂ hδ e₀ (fun t ht => (e t ht).1) (fun t ht => (e t ht).2.1)
    (fun t ht => Classical.choice (e t ht).2.2) t ht
  refine bound.trans_eq ?_
  change error r b K y m * scaleFactor b c T = _
  rw [error,TorusTail.tail,mul_pow,mul_inv_rev,div_eq_mul_inv]
  ring

/-- Operator coefficients for the common wave system, in the order
(momentum, field, three spatial derivatives). -/
structure WaveData where
  velocity : Phase → TorusJacobian.Data
  shift : Phase → TorusWave.Axis → SpatialEnergy.Op H
  q : Phase → TorusWave.Axis → TorusWave.Axis → SpatialEnergy.Op H
  scale : ℝ

def fields (N : WaveData) (w : Phase) :=
  TorusJacobian.fields (N.velocity w) (N.shift w) (N.q w)

def matrices (N : WaveData) : Matrices where
  S w := TorusWave.metric (fields N w) N.scale
  A w := TorusWave.principal (fields N w)

def CoefficientBounds (N : WaveData) (U : ℝ → Phase) (T : Slab) (ρ b c : ℝ) :=
  ∀ᶠ m in atTop, ∀ t, t ∈ T.closed → ∀ z : Modes m, ‖embed s m z - U t‖ ≤ ρ →
    (∃ ell, TorusWave.Regular (fields N (filtered s m z)) N.scale ell) ∧
    Estimates s C (matrices N) m (embed s m z) (U t) b c

theorem symmetrize (N : WaveData) (h : CoefficientBounds s C N U T ρ b c) :
    LocalBounds s C (matrices N) U T ρ b c := by
  filter_upwards [h] with m hm
  intro t ht z near
  obtain ⟨⟨_,p⟩,est⟩ := hm t ht z near
  exact ⟨est,TorusWave.symmetric _ p,TorusWave.positive _ p,TorusWave.principalSym _ p⟩

/-- The same symbol used in the spin generator agrees locally on the
phase slice with the spatial integral of the physical density. The
neighbourhood includes displacements away from the comparison orbit. -/
theorem identify (A : TorusDensity.Atlas s C B) (nz : B ≠ 0) {m : ℕ}
    (D : Apparatus s C m) {z : ℝ → Modes m}
    (traj : Trajectory (chart m) (domain (system s C) s m)
        (restricted (resolution s C) m) z T)
    (inside : ∀ t, t ∈ T.closed → (filtered s m (z t)).fst ∈ A.region) :
    Trajectory (chart m) (domain (system s C) s m)
      (TorusDensity.hamiltonianAt s B A.tetrad m) z T ∧
    ∀ t, t ∈ T.closed → SpinChart.Represents (chart m) D.o D.f
      (TorusDensity.hamiltonianAt s B A.tetrad m) (z t) := by
  have near (t : ℝ) (ht : t ∈ T.closed) :
      restricted (resolution s C) m =ᶠ[𝓝 (z t)] TorusDensity.hamiltonianAt s B A.tetrad m := by
    filter_upwards [(filtered s m).continuous.continuousAt
      ((TorusDensity.openPhase A).mem_nhds (inside t ht))] with w hw
    exact TorusDensity.physical A nz hw
  constructor
  · intro t ht
    obtain ⟨mem,u,du,eq⟩ := traj t ht
    rw [(near t ht).fderiv_eq] at eq
    exact ⟨mem,u,du,eq⟩
  · intro t ht
    have cont : Continuous (SpinChart.decode (chart m)) :=
      (chart m).R.continuous.comp ((chart m).inverseSmooth.continuous.comp
        (SpinChart.project (chart m).e).continuous)
    have atRow := cont.tendsto (SpinChart.row (chart m) (z t))
    rw [SpinChart.recovered] at atRow
    filter_upwards [D.rep _ (traj t ht).1,atRow.eventually (near t ht)] with w hw e
    exact fun phase => (hw phase).trans e

theorem realization {Y α : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {B g : ℝ}
    (A : TorusDensity.Atlas s C B) (frames : α → LocalVariation.Input (system s C) B) (base : α) (unit : 2*B*g^2 = 1) :
    ∃ D : ∀ m, Apparatus s C m, (∀ m, SpinDecode.Observables (D m)) ∧
    (∀ m, 0 < m → TorusMeasurement.Logical (D m)) ∧
    ∀ (U V : ℝ → Phase) (T : Slab) (ρ b c : ℝ) (N : WaveData),
    T.lo < T.hi → 0 < ρ → 0 ≤ b → 0 ≤ c → Reference s C A U V T → CoefficientBounds s C N U T ρ b c →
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
  obtain ⟨D,obs,main⟩ := TorusStability.realization s C (Y := Y) frames base unit
  refine ⟨D,obs,fun m hm => TorusMeasurement.logical hm (D m),?_⟩
  intro U V T ρ b c N pt pρ hb hc ref coeff reg geom wave data
  have nz : B ≠ 0 := by intro e; simp [e] at unit
  have localBounds := symmetrize s C N coeff
  obtain ⟨K,y,hk,init,tests⟩ := prepare s C (matrices N) nz ref localBounds zero_lt_one
  obtain ⟨Z,start,traj,result,joint,read⟩ := main U V T ρ b c K 1 y (matrices N) pt pρ ref.continuous
    ref.velocity hb hc hk zero_lt_one init ref.derivative
    (fun t ht => TorusDensity.regular A nz (ref.regular t ht)) tests reg geom wave (HarmonicInitial.initial data)
  have rates : Spectral s U Z T := by
    apply allOrders s C (matrices N) nz hb hc ref localBounds start
    filter_upwards [traj,result.2.2.2.2.1 ρ pρ] with m h near
    exact ⟨h.1,fun t ht => (near t ht).le⟩
  refine ⟨Z,start,?_,rates,joint,
    TorusOrders.joint ref.data rates (traj.mono fun _ h => h.1) joint,result,read⟩
  filter_upwards [traj,TorusDensity.eventuallyInside A (Z := Z) ref.continuous ref.regular
    result.2.2.2.2.1] with m h inside
  exact ⟨h.1,identify s C A nz (D m) h.1 inside⟩

end Gravity.TorusRealization
