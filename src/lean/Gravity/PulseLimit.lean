module
public import Gravity.SpinPulse
public import Gravity.Realization

/-! Measure the energy on a displaced state in the two limits.
A common symplectic form determines the pulse generator. No finite
cutoff energy is assumed to be exactly quadratic in the pulse size. -/
noncomputable section
@[expose] public section
namespace Gravity.PulseLimit
open Filter Realization SpinRealization SpinContinuum LegendreFlow
open scoped Topology

def order : Filter (ℕ × ℕ) := atTop.curry atTop

theorem proper : order.NeBot := by
  constructor
  intro h
  have bad : ∀ᶠ _ in order, False := by rw [h]; simp
  obtain ⟨_, hj⟩ := (eventually_curry_iff.mp bad).exists
  exact hj.exists.choose_spec

theorem iterated {x : ℕ × ℕ → ℝ} {y : ℕ → ℝ} {z : ℝ}
    (first : ∀ᶠ m in atTop, Tendsto (fun j => x (m,j)) atTop (𝓝 (y m)))
    (second : Tendsto y atTop (𝓝 z)) : Tendsto x order (𝓝 z) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  apply eventually_curry_iff.mpr
  filter_upwards [first,Metric.tendsto_nhds.mp second _ (half_pos hε)] with m h hm
  filter_upwards [Metric.tendsto_nhds.mp h _ (half_pos hε)] with J hj
  exact (dist_triangle _ (y m) _).trans_lt ((add_lt_add hj hm).trans_eq (add_halves ε))

variable {E Q P W : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {X σ : ℕ → Type} [∀ m, NormedAddCommGroup (X m)] [∀ m, NormedSpace ℝ (X m)]
  [∀ m, Fintype (σ m)] [∀ m, Nonempty (σ m)]
  {L : Model E Q P W} (S : Scheme L X σ)
  (D : ∀ m, Device (S.C m) (S.K m) (restricted S m))
  (Z : ∀ m, ℝ → X m)

def read (d : ∀ m, X m) (t r : ℝ) (n : ℕ × ℕ) :=
  let m := n.1
  let l := (S.B (S.embed m (d m))).comp (S.embed m)
  SpinPulse.sample (D m) l (Z m 0) t r n.2

def second (d : ∀ m, X m) (t s : ℝ) (n : ℕ × ℕ) :=
  (read S D Z d t s n + read S D Z d t (-s) n - 2 * read S D Z d t 0 n) / s^2

def difference (H : E → ℝ) (x v : E) (s : ℝ) :=
  (H (x + s • v) + H (x + (-s) • v) - 2 * H x) / s^2

def Tests (t : ℝ) (x : E) :=
  ∀ (d : ∀ m, X m) (v : E) (s : ℝ), s ≠ 0 →
    Tendsto (fun m => S.embed m (d m)) atTop (𝓝 v) →
    (∀ᶠ m : ℕ in atTop, ∀ r : ℝ, |r| ≤ |s| → Z m t + r • d m ∈ S.K m) →
    (∀ r : ℝ, |r| ≤ |s| → ContinuousAt (energy L) (x + r • v)) →
    Tendsto (second S D Z d t s) order (𝓝 (difference (energy L) x v s))

theorem tests {T : Slab} {t : ℝ} {x : E} (ht : t ∈ T.closed)
    (traj : ∀ᶠ m : ℕ in atTop, Trajectory (S.C m) (S.K m) (restricted S m) (Z m) T)
    (close : Tendsto (fun m => S.embed m (Z m t)) atTop (𝓝 x)) :
    Tests S D Z t x := by
  intro d v s _hs approx stay cont
  have pulse (r : ℝ) (hr : |r| ≤ |s|) :
      Tendsto (read S D Z d t r) order (𝓝 (energy L (x + r • v))) := by
    apply iterated (y := fun m => restricted S m (Z m t + r • d m))
    · filter_upwards [traj,stay] with m path good
      exact SpinPulse.displaced (D m) (show 0 < rows m by unfold rows; omega)
        (S.regular m) (S.smooth m) path ht (d := d m)
        (L := (S.B (S.embed m (d m))).comp (S.embed m)) (fun y => S.form m _ y)
        (fun w hw => good w (hw.trans hr))
    have l : Tendsto (fun m => S.embed m (Z m t + r • d m)) atTop (𝓝 (x + r • v)) := by
      simp_rw [map_add, map_smul]
      exact close.add (approx.const_smul r)
    exact (cont r hr).tendsto.comp (HamiltonLimit.tests S.op S.approx l)
  have h := (((pulse s le_rfl).add (pulse (-s) (abs_neg s).le)).sub
    ((pulse 0 (by simp)).const_mul 2)).div_const (s^2)
  rw [zero_smul, add_zero] at h
  exact h

end Gravity.PulseLimit
