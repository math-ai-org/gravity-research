module
public import Gravity.TorusLinear
public import Gravity.TorusRealization

/-! Freeze the principal coefficients at the smooth reference, retaining
their time dependence. The control hypotheses do not mention a cutoff,
a projected state or a finite trajectory. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusFrozen
variable {profile : TorusScheme.Profile} [TorusScheme.Coding profile]
open TorusModes TorusEmbedding TorusLegendre TorusStability TorusLimit TorusScheme
open TorusRealization TorusTaylor TorusGraph TorusTail SpatialEnergy
open Realization SpinRealization Filter Set
open scoped Topology ContDiff

variable (s : ℕ) (C : Coefficients) {B : ℝ} {T : Slab} {b c : ℝ} {A : TorusDensity.Atlas s C B}
  {U V : ℝ → Phase} {N : WaveData} {R : ℝ → Op G}

/-- The decomposition of the Hamiltonian Hessian is only required at U(t).
The metric and principal matrices come from the same wave data. -/
structure Linearization (N : WaveData) (U : ℝ → Phase) (R : ℝ → Op G) (T : Slab) (b c : ℝ) : Prop where
  derivative : ∀ t, t ∈ T.closed → HasDerivAt (fun u => (matrices N).S (U u)) (R t) t
  regular : ∀ t, t ∈ T.closed → ∃ ell, TorusWave.Regular (fields N (U t)) N.scale ell
  bounded : ∀ t, t ∈ T.closed → ‖(matrices N).S (U t)‖ ≤ b
  time : ∀ t, t ∈ T.closed → ‖R t‖ ≤ b
  coeff : ∀ t, t ∈ T.closed → ∀ i, ‖(matrices N).A (U t) i‖ ≤ b
  translate : ∀ t, t ∈ T.closed → TorusKernel.Lipschitz ((matrices N).S (U t)) c
  product : ∀ t, t ∈ T.closed → ∀ i,
    TorusKernel.Lipschitz ((matrices N).S (U t) * (matrices N).A (U t) i) c
  budget : ∀ i, TorusKernel.moment (TorusKernel.derivativeSymbol i) * c ≤ b
  hessian : ∀ t, t ∈ T.closed → ∃ L : Op G, ‖L‖ + 1 ≤ b ∧
    TorusLinear.HessianForm s C (U t) ((matrices N).A (U t)) L

theorem control (d : Linearization s C N U R T b c) {t : ℝ} (ht : t ∈ T.closed) :
    Control ((matrices N).S (U t)) (R t) ((matrices N).A (U t)) b c := by
  obtain ⟨ell,p⟩ := d.regular t ht
  exact ⟨d.bounded t ht,d.time t ht,d.coeff t ht,d.translate t ht,d.product t ht,d.budget,
    TorusWave.symmetric _ p,TorusWave.positive _ p,TorusWave.principalSym _ p⟩

theorem interiorPath (nz : B ≠ 0) (ref : Reference s C A U V T) :
    ∀ t, t ∈ T.closed → U t ∈ region (system s C) :=
  fun t ht => TorusLegendre.inside s C (TorusDensity.regular A nz (ref.regular t ht))

theorem projectionNear (ref : Reference s C A U V T) :
    ∀ᶠ m in atTop, ∀ t, t ∈ T.closed → ‖embed s m (project s m (U t)) - U t‖ < width s m := by
  let k := 1 + TorusConsistency.loss s + 1
  obtain ⟨L,_,h⟩ := ref.data k
  filter_upwards [eventually_gt_atTop 0,dominated s k (by unfold k; omega) L] with m hm near
  intro t ht
  obtain ⟨y,e,hy⟩ := h t ht
  have hu := TorusGradient.unitPos
  have hp : 0 ≤ TorusTail.tail k m := by unfold TorusTail.tail; positivity
  rw [partialSum,e]
  exact (projection hm k y).trans_lt ((mul_le_mul_of_nonneg_left hy hp).trans_lt near)

def measure := MeasureTheory.Measure.dirac (0:ℝ)

/-- Both the initial projection and the maximum permitted error shrink
with m. The consistency order r can be chosen independently. -/
theorem localEstimate (nz : B ≠ 0) (hb : 0 ≤ b)
    (ref : Reference s C A U V T) (d : Linearization s C N U R T b c) {r : ℕ} (hr : 0 < r) :
    ∃ K : ℝ, ∃ y : Phase, 0 ≤ K ∧ ∀ᶠ m in atTop,
      Continuation.Local (resolution s C) measure (Fin 3) m (project s m (U 0)) U T
        (width s m) b (cost c) (2*TorusGradient.unit) (error r b K y m) := by
  have ok := interiorPath s C nz ref
  have zero : 0 ∈ T.closed := T.zero
  obtain ⟨_,_,high⟩ := ref.data r
  obtain ⟨y,init,_⟩ := high 0 zero
  obtain ⟨ρ,hρ,tube⟩ := tubePath _ s ref.continuous ok
  obtain ⟨K,hk,est⟩ := TorusConsistency.consistency s C hr ref.continuous
    (fun t ht => TorusDensity.regular A nz (ref.regular t ht))
    (fun t ht => TorusConsistency.finiteTests s C (ref.gaugeFlow t ht)) (ref.data _) (ref.speed _)
  refine ⟨K,y,hk,?_⟩
  filter_upwards [eventually_gt_atTop 0,est,tube,(shrinks s).eventually (gt_mem_nhds hρ),
    projectionNear s C ref,TorusTaylor.uniform s C ref.continuous ok (ref.data _)]
    with m hm consistent domainAt narrow proj taylor
  have within (t : ℝ) (ht : t ∈ T.closed) (z : Modes m) (h : ‖embed s m z - U t‖ ≤ width s m) :
      z ∈ domain (system s C) s m := domainAt t ht z (h.trans (le_of_lt narrow))
  refine ⟨proj 0 zero,within,?_,?_⟩
  · intro z hz
    have k : filtered s m z ∈ region (system s C) := TorusScheme.inside _ _ hz.2
    exact (show ContDiffAt ℝ ∞ (LegendreFlow.energy (system s C)) (filtered s m z) ∧
      LegendreFlow.Regular (system s C) (filtered s m z) from interior_subset k).1.differentiableAt
      (by simp)
  intro a aT q start traj near
  let x := fun t => embed s m (q t)
  let S := fun t => (matrices N).S (U t)
  have hu := TorusGradient.unitPos
  have hp : 0 ≤ TorusTail.tail r m := by unfold TorusTail.tail; positivity
  refine ⟨fun t => pull (S t),fun t => pull (R t),fun t => rhs s C m (x t) - V t,
    show 0 ≤ error r b K y m by unfold error size; positivity,?_,?_⟩
  · have b₀ : ‖S 0‖ ≤ b := d.bounded 0 zero
    change energy (pull (S 0)) (embed s m (q 0) - U 0) ≤ _
    rw [start,partialSum,init]
    exact initial hm hb hk b₀
  intro t ht
  have hT := aT ht
  have dx : HasDerivAt x (rhs s C m (x t)) t :=
    TorusEquation.evolution s (velocity C) (action s C) traj ht
  have hx : project s m (x t) ∈ domain (system s C) s m := by
    apply within t hT
    rw [partialSum,show x t = embed s m (q t) from rfl,TorusOrders.supported]
    exact near t ht
  have hy := within t hT _ (proj t hT).le
  obtain ⟨L,hL,form⟩ := d.hessian t hT
  have linear := TorusLinear.nonlinear s C hx hy form hL (taylor t hT _ (near t ht))
  have defect : ‖rhs s C m (U t) - V t‖ ≤ error r b K y m :=
    (consistent t hT).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hp)
  obtain ⟨data⟩ := decomposeAt s C hm (control s C d hT) linear defect
  exact ⟨dx.sub (ref.derivative t hT),pullDerivative (d.derivative t hT),
    ⟨.ambient lift (smooth m) (S t) (R t) iso (commute m)
      (pullPair (S t)) (pullPair (R t)) data⟩⟩

theorem propagate {m : ℕ} {q : ℝ → Modes m} {P Q : ℝ → Op Phase} {w : ℝ → Phase} {δ : ℝ}
    (hm : 0 < m) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (est : Continuation.Estimate (resolution s C) measure (Fin 3) m
      (fun t => embed s m (q t) - U t) T b (cost c) (2*TorusGradient.unit) δ P Q w) :
    ∀ t, t ∈ T.closed → ‖embed s m (q t) - U t‖ ≤ δ * scaleFactor b c T := by
  obtain ⟨hδ,e₀,e⟩ := est
  have h₁ : 0 ≤ cost c := mul_nonneg (TorusKernel.momentPos _) hc
  have h₂ : 0 ≤ 2*TorusGradient.unit := mul_nonneg (by norm_num) TorusGradient.unitPos.le
  exact SpatialEnergy.uniformWitness (by exact_mod_cast hm : (0:ℝ) < m) hb h₁ h₂ hδ e₀
    (fun t ht => (e t ht).1) (fun t ht => (e t ht).2.1)
    (fun t ht => Classical.choice (e t ht).2.2)

/-- Once one order has kept the trajectory in the shrinking tube, apply
the error estimate at every order to this same trajectory. -/
theorem rates (nz : B ≠ 0) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ref : Reference s C A U V T) (d : Linearization s C N U R T b c)
    {Z : ∀ m, ℝ → Modes m} (start : ∀ m, Z m 0 = project s m (U 0))
    (traj : ∀ᶠ m in atTop, Trajectory (chart m) (domain (system s C) s m)
      (restricted (resolution s C) m) (Z m) T ∧
      ∀ t, t ∈ T.closed → ‖embed s m (Z m t) - U t‖ ≤ width s m) :
    Spectral s U Z T := by
  intro r hr
  obtain ⟨K,y,hk,localEst⟩ := localEstimate s C nz hb ref d hr
  have hu := TorusGradient.unitPos
  refine ⟨(TorusGradient.unit^r)⁻¹ * size b K y * scaleFactor b c T,
    by unfold size scaleFactor; positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0,traj,localEst] with m hm pair data
  obtain ⟨P,Q,w,e⟩ := data.estimate T Subset.rfl (Z m) (start m) pair.1 pair.2
  intro t ht
  refine (propagate s C (q := Z m) (U := U) hm hb hc e t ht).trans_eq ?_
  rw [error,TorusTail.tail,mul_pow,mul_inv_rev,div_eq_mul_inv]
  ring

theorem trajectories (nz : B ≠ 0) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ref : Reference s C A U V T) (d : Linearization s C N U R T b c) :
    ∃ (Z : ∀ m, ℝ → Modes m) (P Q : ℕ → ℝ → Op Phase) (W : ℕ → ℝ → Phase) (δ : ℕ → ℝ),
      (∀ m, Z m 0 = project s m (U 0)) ∧ Tendsto δ atTop (𝓝 0) ∧
      (∀ᶠ m in atTop, Trajectory (chart m) (domain (system s C) s m)
        (restricted (resolution s C) m) (Z m) T ∧
        ∀ t, t ∈ T.core → DifferentiableAt ℝ (LegendreFlow.energy (system s C)) (filtered s m (Z m t))) ∧
      (∀ᶠ m in atTop, Continuation.Estimate (resolution s C) measure (Fin 3) m
        (fun t => embed s m (Z m t) - U t) T b (cost c) (2*TorusGradient.unit) (δ m) (P m) (Q m) (W m)) ∧
      Spectral s U Z T := by
  let r := 1 + TorusConsistency.loss s + 1
  have hr : 0 < r := by unfold r; omega
  obtain ⟨K,y,_,data⟩ := localEstimate s C nz hb ref d hr
  have small : ∀ᶠ m in atTop, error r b K y m * scaleFactor b c T < width s m := by
    simpa only [error,mul_assoc] using dominated s r (by unfold r; omega) (size b K y * scaleFactor b c T)
  have h₁ : 0 ≤ cost c := mul_nonneg (TorusKernel.momentPos _) hc
  have h₂ : 0 ≤ 2*TorusGradient.unit := mul_nonneg (by norm_num) TorusGradient.unitPos.le
  obtain ⟨Z,P,Q,W,start,traj,est⟩ := Continuation.familyWithRadii (resolution s C) measure
    (ι := Fin 3) (ρ := width s) (δ := error r b K y) (seed := fun m => project s m (U 0))
    ref.continuous hb h₁ h₂ small data
  refine ⟨Z,P,Q,W,error r b K y,start,vanishes hr b K y,traj,est,rates s C nz hb hc ref d start ?_⟩
  filter_upwards [eventually_gt_atTop 0,traj,est,small] with m hm pair e less
  refine ⟨pair.1,fun t ht => ?_⟩
  exact (propagate s C (q := Z m) (U := U) hm hb hc e t ht).trans less.le

open GaugeVariation
open LocalVariation (path)

/-- The continuum Hessian and wave coefficients are specified on the
reference curve only. In particular, no finite stability estimate or
finite path is an input to this theorem. -/
theorem realization {Y α : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {B g : ℝ}
    (A : TorusDensity.Atlas s C B) (frames : α → LocalVariation.Input (system s C) B)
    (base : α) (unit : 2*B*g^2 = 1) :
    ∃ D : ∀ m, Apparatus s C m, (∀ m, SpinDecode.Observables (D m)) ∧
    (∀ m, 0 < m → TorusMeasurement.Logical (D m)) ∧
    ∀ (U V : ℝ → Phase) (T : Slab) (b c : ℝ) (N : WaveData) (R : ℝ → Op G),
    T.lo < T.hi → 0 ≤ b → 0 ≤ c → Reference s C A U V T → Linearization s C N U R T b c →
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
  obtain ⟨D,obs,limit⟩ := EinsteinLimit.ofTrajectories (ι := Fin 3) (Y := Y)
    measure (resolution s C) frames base unit
  refine ⟨D,obs,fun m hm => TorusMeasurement.logical hm (D m),?_⟩
  intro U V T b c N R pt hb hc ref d reg geom wave data
  have nz : B ≠ 0 := by intro e; simp [e] at unit
  have ok := interiorPath s C nz ref
  have good (t : ℝ) (ht : t ∈ T.core) : HasDerivAt U (V t) t ∧
      ContDiffAt ℝ 1 (LegendreFlow.energy (system s C)) (U t) ∧
      LegendreFlow.Regular (system s C) (U t) := by
    have k : ContDiffAt ℝ ∞ (LegendreFlow.energy (system s C)) (U t) ∧
        LegendreFlow.Regular (system s C) (U t) := interior_subset (ok t (Ioo_subset_Icc_self ht))
    exact ⟨ref.derivative t (Ioo_subset_Icc_self ht),k.1.of_le (by simp),k.2⟩
  obtain ⟨Z,P,Q,W,δ,start,small,traj,est,spectral⟩ := trajectories s C nz hb hc ref d
  have h₁ : 0 ≤ cost c := mul_nonneg (TorusKernel.momentPos _) hc
  have h₂ : 0 ≤ 2*TorusGradient.unit := mul_nonneg (by norm_num) TorusGradient.unitPos.le
  have result := limit Z U V T P Q W δ b (cost c) (2*TorusGradient.unit)
    pt ref.velocity hb h₁ h₂ small good traj est reg geom wave (HarmonicInitial.initial data)
  have flow := traj.mono (fun _ h => h.1)
  have joint := TorusDecode.joint (s := s) (v := velocity C) (l := action s C)
    D flow result.2.2.2.2.1
  refine ⟨Z,start,?_,spectral,joint,TorusOrders.joint ref.data spectral flow joint,result,?_⟩
  · filter_upwards [flow,TorusDensity.eventuallyInside A (Z := Z) ref.continuous ref.regular
      result.2.2.2.2.1] with m h inside
    exact ⟨h,TorusRealization.identify s C A nz (D m) h inside⟩
  intro t ht
  obtain ⟨ρ,hρ,tube⟩ := tubePath _ s ref.continuous ok
  have close : Tendsto (fun m => embed s m (Z m t)) atTop (𝓝 (U t)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [result.2.2.2.2.1 ε hε] with m h
    rw [dist_eq_norm]
    exact h t ht
  refine ScalarExperiment.construct (result.2.2.1 t ht).1 close hρ
    (tube.mono fun _ h => h t ht) ?_
  filter_upwards [isOpen_interior.mem_nhds (ok t ht)] with y hy
  exact (show ContDiffAt ℝ ∞ (LegendreFlow.energy (system s C)) y ∧
    LegendreFlow.Regular (system s C) y from interior_subset hy).2

end Gravity.TorusFrozen
