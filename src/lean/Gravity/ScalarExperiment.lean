module
public import Gravity.ScalarAction

/-! Choose a finite direction and a nonzero pulse for each pair of
profiles. The candidate metric is quantified after these choices. -/
noncomputable section
@[expose] public section
namespace Gravity.ScalarExperiment
open ScalarResponse ScalarReadout ScalarAction LegendreFlow Realization PulseLimit SpinContinuum
open Filter
open scoped Topology

variable {E Q P W : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {X σ : ℕ → Type} [∀ m, NormedAddCommGroup (X m)] [∀ m, NormedSpace ℝ (X m)]
  [∀ m, Fintype (σ m)] {L : Model E Q P W} {x : E} {S : Scheme L X σ}
  {D : ∀ m, Device (S.C m) (S.K m) (restricted S m)}
  {Z : ∀ m, ℝ → X m} {t ρ : ℝ}

theorem small (v : E) (rad : 0 < ρ) (reg : ∀ᶠ y in 𝓝 x, Regular L y) :
    ∃ s : ℝ, 0 < s ∧ ∀ r : ℝ, |r| ≤ |s| →
      |r| * (‖v‖+1) < ρ/2 ∧ Regular L (x + r • v) := by
  have cont : Continuous (fun r : ℝ => x + r • v) := by fun_prop
  have step : Tendsto (fun r : ℝ => x + r • v) (𝓝 0) (𝓝 x) := by
    simpa using cont.tendsto 0
  have size : ∀ᶠ r : ℝ in 𝓝 0, |r| * (‖v‖+1) < ρ/2 :=
    (show Continuous (fun r : ℝ => |r| * (‖v‖+1)) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using half_pos rad))
  obtain ⟨δ,hd,h⟩ := Metric.eventually_nhds_iff.mp (size.and (step.eventually reg))
  refine ⟨δ/2,half_pos hd,fun r hr => h ?_⟩
  rw [Real.dist_eq,sub_zero]
  rw [abs_of_pos (half_pos hd)] at hr
  exact hr.trans_lt (half_lt_self hd)

theorem regularEnergy (reg : Regular L x) : ContinuousAt (energy L) x := by
  have h := (L.pair.comp L.momentum).continuous.continuousAt (x := x)
  exact (h.clm_apply reg.dv.continuousAt).sub
    (reg.dl.continuousAt.comp (L.position.continuous.continuousAt.prodMk_nhds reg.dv.continuousAt))

def Recovery (S : Scheme L X σ) (D : ∀ m, Device (S.C m) (S.K m) (restricted S m))
    (Z : ∀ m, ℝ → X m) (t : ℝ) (x : E) :=
  ∀ v : Profile → Profile → E, ∃ P : Probes S Z t x, P.v = v ∧
    ∀ R : Sector L x, R.vary = v → Matches D P R.M ∧
      ∀ N, Matches D P N → R.M.N = N.N ∧ R.M.C.β = N.C.β ∧ R.M.q = N.q

theorem construct (test : Tests S D Z t x)
    (close : Tendsto (fun m => S.embed m (Z m t)) atTop (𝓝 x))
    (rad : 0 < ρ)
    (tube : ∀ᶠ m : ℕ in atTop, ∀ y, ‖S.embed m y - x‖ ≤ ρ → y ∈ S.K m)
    (reg : ∀ᶠ y in 𝓝 x, Regular L y) :
    Recovery S D Z t x := by
  intro v
  choose d approx using fun p f => S.dense (v p f)
  choose s pos size using fun p f => small (v p f) rad reg
  have stay (p f : Profile) : ∀ᶠ m : ℕ in atTop, ∀ r : ℝ, |r| ≤ |s p f| →
      Z m t + r • d p f m ∈ S.K m := by
    filter_upwards [tube,Metric.tendsto_nhds.mp close _ (half_pos rad),
      (approx p f).norm.eventually (gt_mem_nhds (lt_add_one ‖v p f‖))] with m mem near bound
    intro r hr
    apply mem
    rw [map_add,map_smul,add_sub_right_comm]
    rw [dist_eq_norm] at near
    have e := mul_le_mul_of_nonneg_left (le_of_lt bound) (abs_nonneg r)
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs]
    exact ((add_lt_add near (e.trans_lt (size p f r hr).1)).trans_eq (add_halves ρ)).le
  let P : Probes S Z t x := {
    v := v
    d := d
    s := s
    size := fun p f _ _ => (pos p f).ne'
    approx := fun p f _ _ => approx p f
    stay := fun p f _ _ => stay p f
    cont := fun p f _ _ r hr => regularEnergy (size p f r hr).2 }
  refine ⟨P,rfl,fun R hv => ?_⟩
  have measured : Matches D P R.M := by
    intro p f hp hf
    have e := central R hp hf (pos p f).ne' reg.self_of_nhds
      (by rw [hv]; exact (size p f _ le_rfl).2)
      (by rw [hv]; exact (size p f _ (abs_neg _).le).2)
    rw [hv] at e
    rw [← e]
    exact test _ _ _ (pos p f).ne' (approx p f) (stay p f) (P.cont p f hp hf)
  let _ := proper
  exact ⟨measured, fun N hn => recover R.M N
    (fun p f hp hf => tendsto_nhds_unique (measured p f hp hf) (hn p f hp hf))⟩

end Gravity.ScalarExperiment
