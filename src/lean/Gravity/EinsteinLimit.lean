module
public import Gravity.LocalVariation
public import Gravity.Continuation
public import Gravity.ScalarExperiment
public import Gravity.SpinJoint

/-! Conditional synthesis. A Scheme, LocalVariation.Input, Continuation.Local,
Geometry and Reduction have to be constructed for the particular
Hamiltonian in the paper. This file does not postulate their existence. -/
noncomputable section
@[expose] public section
namespace Gravity.EinsteinLimit
open Realization GaugeVariation SpinRealization SpinContinuum LegendreFlow Filter
open LocalVariation (path)
open scoped ContDiff Topology

variable {E Q P W : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {X σ : ℕ → Type} [∀ m, NormedAddCommGroup (X m)] [∀ m, NormedSpace ℝ (X m)]
  [∀ m, Fintype (σ m)] [∀ m, Nonempty (σ m)]
  {L : Model E Q P W} {B g : ℝ}

def Limit (S : Scheme L X σ) (D : ∀ m, Device (S.C m) (S.K m) (restricted S m))
    (Z : ∀ m, ℝ → X m) (U V : ℝ → E) (T : Slab) (F : LocalVariation.Input L B) (g : ℝ) :=
    (∀ l : E →L[ℝ] ℝ, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ m : ℕ in atTop, ∀ᶠ J : ℕ in atTop, ∀ t, t ∈ T.closed →
        discrepancy (D m) J (Z m) (l.comp (S.embed m)) (l (U t)) t < ε) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, ∀ᶠ J : ℕ in atTop, ∀ t, t ∈ T.closed →
      ‖S.embed m (SpinDecode.decode (D m) J (Z m 0) t) - U t‖ < ε) ∧
    (∀ t, t ∈ T.closed → PulseLimit.Tests S D Z t (U t) ∧
      ∀ (P : ScalarReadout.Probes S Z t (U t)) (M : ScalarResponse.ADM),
        ScalarReadout.Coupling (energy L) (U t) P.v P.s M →
        ScalarReadout.Matches D P M ∧ ∀ N, ScalarReadout.Matches D P N →
          M.N = N.N ∧ M.C.β = N.C.β ∧ M.q = N.q) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, ∀ J : ℕ, SpinJoint.budget (D m) (S.embed m) ≤ J →
      ∀ t, t ∈ T.closed → ‖S.embed m (SpinDecode.decode (D m) J (Z m 0) t) - U t‖ < ε) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, ∀ t, t ∈ T.closed → ‖S.embed m (Z m t) - U t‖ < ε) ∧
    EinsteinScalar (path F U V) g T

theorem ofTrajectories {ι Ω Y α : Type} [Fintype ι] [MeasurableSpace Ω]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (μ : MeasureTheory.Measure Ω) (S : Scheme L X σ)
    (frames : α → LocalVariation.Input L B) (base : α) (unit : 2*B*g^2 = 1) :
    ∃ D : ∀ m, Device (S.C m) (S.K m) (restricted S m),
    (∀ m, SpinDecode.Observables (D m)) ∧
    ∀ (Z : ∀ m, ℝ → X m) (U V : ℝ → E) (T : Slab)
      (A R : ℕ → ℝ → SpatialEnergy.Op E) (W' : ℕ → ℝ → E) (δ : ℕ → ℝ) (b c d : ℝ),
    T.lo < T.hi → ContinuousOn V (TimeTest.interiorTime T) →
    0 ≤ b → 0 ≤ c → 0 ≤ d → Tendsto δ atTop (𝓝 0) →
    (∀ t, t ∈ T.core → HasDerivAt U (V t) t ∧ ContDiffAt ℝ 1 (energy L) (U t) ∧
      Regular L (U t)) →
    (∀ᶠ m : ℕ in atTop, Trajectory (S.C m) (S.K m) (restricted S m) (Z m) T ∧
      ∀ s, s ∈ T.core → DifferentiableAt ℝ (energy L) (S.filter m (S.embed m (Z m s)))) →
    (∀ᶠ m : ℕ in atTop,
      let e := fun s => S.embed m (Z m s) - U s
      0 ≤ δ m ∧ SpatialEnergy.energy (A m 0) (e 0) ≤ (δ m)^2 ∧
      ∀ s, s ∈ T.closed → HasDerivAt e (W' m s) s ∧ HasDerivAt (A m) (R m s) s ∧
        Nonempty (SpatialEnergy.Witness ι Ω μ (S.filter m) (A m s) (R m s)
          (e s) (W' m s) b c d m (δ m))) →
    (∀ r t, t ∈ T.core → U t ∈ (frames r).region) →
    Geometry (path (frames base) U V) (fun r => path (frames r) U V) T →
    Reduction Y (path (frames base) U V) T → Initial (path (frames base) U V) g →
    Limit S D Z U V T (frames base) g := by
  obtain ⟨D, limit⟩ := variational (ι := ι) S μ
  have hn (m : ℕ) : 0 < rows m := by unfold rows; omega
  refine ⟨D, fun m => SpinDecode.observables (D m) (hn m) (S.inverse m) (S.compact m)
    (S.regular m) (S.smooth m), ?_⟩
  intro Z U V T A R W' δ b c d pos cv hb hc hd small reg finite flow region geom wave initial
  obtain ⟨observations, stat⟩ :=
    limit Z U V T A R W' δ b c d hb hc hd small reg finite flow
  have ad (r : α) : LocalVariation.Admissible L (frames r).region U V T :=
    ⟨cv, fun t ht => ⟨region r t ht,(reg t ht).1,(stat.1 t ht).1⟩⟩
  have eq (r : α) := LocalVariation.equations (frames r) unit stat (ad r)
  have uniform (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ m : ℕ in atTop, ∀ t, t ∈ T.closed → ‖S.embed m (Z m t) - U t‖ < ε := by
    let k := Real.sqrt (2 * Real.exp ((SpatialEnergy.exponent ι b c d + 1)*T.radius))
    have lim : Tendsto (fun m => δ m * k) atTop (𝓝 0) := by simpa using small.mul_const k
    filter_upwards [eventually_gt_atTop 0, flow, lim.eventually (gt_mem_nhds hε)] with m hm data close
    intro t ht
    obtain ⟨hδ, init, h⟩ := data
    have err := SpatialEnergy.uniformWitness (by exact_mod_cast hm : (0:ℝ) < m) hb hc hd hδ init
      (fun s hs => (h s hs).1) (fun s hs => (h s hs).2.1)
      (fun s hs => Classical.choice (h s hs).2.2) t ht
    exact err.trans_lt close
  refine ⟨observations, ?_, ?_, SpinJoint.diagonal D S.embed S.regular S.smooth
    (finite.mono fun _ h => h.1) uniform, uniform, einstein (eq base)
    (fun r t ht x => (eq r t ht x).1) geom wave initial pos⟩
  · intro ε hε
    filter_upwards [finite, uniform _ (half_pos hε)] with m traj close
    filter_upwards [SpinDecode.reconstruct (D m) (hn m) (S.regular m) (S.smooth m)
      traj.1 (S.embed m) (half_pos hε)] with J hj
    intro t ht
    refine (norm_sub_le_norm_sub_add_norm_sub _ (S.embed m (Z m t)) _).trans_lt ?_
    exact (add_lt_add (hj t ht) (close t ht)).trans_eq (add_halves ε)
  · intro t ht
    have test := PulseLimit.tests S D Z (x := U t) ht (finite.mono (fun _ h => h.1)) (by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      filter_upwards [uniform ε hε] with m hm
      rw [dist_eq_norm]
      exact hm t ht)
    exact ⟨test, ScalarReadout.identify test⟩

/-- All experiments use the same symbol at a given resolution. The
assumptions on a family of solutions come after the choice of devices.
Only four Einstein projections occur in the initial constraints. -/
theorem conditional {ι Ω Y α : Type} [Fintype ι] [MeasurableSpace Ω]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (μ : MeasureTheory.Measure Ω) (S : Scheme L X σ)
    (frames : α → LocalVariation.Input L B) (base : α) (unit : 2*B*g^2 = 1) :
    ∃ D : ∀ m, Device (S.C m) (S.K m) (restricted S m),
    (∀ m, SpinDecode.Observables (D m)) ∧
    ∀ (seed : ∀ m, X m) (U V : ℝ → E) (T : Slab) (ρ b c d : ℝ) (δ : ℕ → ℝ),
    T.lo < T.hi → 0 < ρ → ContinuousOn U T.closed → ContinuousOn V (TimeTest.interiorTime T) →
    0 ≤ b → 0 ≤ c → 0 ≤ d → Tendsto δ atTop (𝓝 0) →
    (∀ t, t ∈ T.core → HasDerivAt U (V t) t ∧ ContDiffAt ℝ 1 (energy L) (U t) ∧
      Regular L (U t)) →
    (∀ᶠ m : ℕ in atTop, Continuation.Local S μ ι m (seed m) U T ρ b c d (δ m)) →
    (∀ r t, t ∈ T.core → U t ∈ (frames r).region) →
    Geometry (path (frames base) U V) (fun r => path (frames r) U V) T →
    Reduction Y (path (frames base) U V) T → Initial (path (frames base) U V) g →
    ∃ Z : ∀ m, ℝ → X m, (∀ m, Z m 0 = seed m) ∧
      (∀ᶠ m : ℕ in atTop, Trajectory (S.C m) (S.K m) (restricted S m) (Z m) T) ∧
      Limit S D Z U V T (frames base) g ∧
      ∀ t, t ∈ T.closed → (∀ᶠ y in 𝓝 (U t), Regular L y) →
        ScalarExperiment.Recovery S D Z t (U t) := by
  obtain ⟨D,obs,limit⟩ := ofTrajectories (ι := ι) (Y := Y) μ S frames base unit
  refine ⟨D,obs,?_⟩
  intro seed U V T ρ b c d δ pos rad cont cv hb hc hd small reg data region geom wave initial
  obtain ⟨Z,A,R,w,init,traj,est⟩ := Continuation.family S μ rad cont hb hc hd small data
  have result := limit Z U V T A R w δ b c d pos cv hb hc hd small reg traj est
    region geom wave initial
  refine ⟨Z,init,traj.mono (fun _ h => h.1),result,fun t ht openReg => ?_⟩
  have close : Tendsto (fun m => S.embed m (Z m t)) atTop (𝓝 (U t)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [result.2.2.2.2.1 ε hε] with m h
    rw [dist_eq_norm]
    exact h t ht
  exact ScalarExperiment.construct (result.2.2.1 t ht).1 close rad
    (data.mono fun m h => h.tube t ht) openReg

end Gravity.EinsteinLimit
