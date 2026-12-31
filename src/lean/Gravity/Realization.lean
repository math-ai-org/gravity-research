module
public import Gravity.LegendreFlow

/-! Common variational limit of the spin experiments. The finite symbol
is the Legendre transform evaluated on the filtered inclusion. The same
function enters both the limit of the experiments and the first variation.
No Hamilton or Euler equation for the limiting path is assumed. -/
noncomputable section
@[expose] public section
namespace Gravity.Realization
open SpinChart SpinRealization SpinContinuum LegendreFlow Set Filter MeasureTheory
open scoped ContDiff Topology Interval

variable {E Q P W : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {X σ : ℕ → Type} [∀ m, NormedAddCommGroup (X m)] [∀ m, NormedSpace ℝ (X m)]
  [∀ m, Fintype (σ m)] [∀ m, Nonempty (σ m)]

/-- The conditions on the resolution and on the Lagrangian are separate
from those on a solution. The regular region is fixed at each resolution. -/
structure Scheme (L : Model E Q P W) (X σ : ℕ → Type) [∀ m, NormedAddCommGroup (X m)]
    [∀ m, NormedSpace ℝ (X m)] [∀ m, Fintype (σ m)] where
  C : ∀ m, Chart (X m) (σ m) (rows m)
  inverse : ∀ m, ContDiff ℝ ∞ (C m).Ψ
  K : ∀ m, Set (X m)
  compact : ∀ m, IsCompact (K m)
  regular : ∀ m x, x ∈ K m → ‖encode (C m) x‖ < 1
  embed : ∀ m, X m →L[ℝ] E
  filter : ℕ → E →L[ℝ] E
  op : ∀ m, ‖filter m‖ ≤ 1
  approx : ∀ v, Tendsto (fun m => filter m v) atTop (𝓝 v)
  dense : ∀ w, ∃ Y : ∀ m, X m, Tendsto (fun m => embed m (Y m)) atTop (𝓝 w)
  B : E →L[ℝ] E →L[ℝ] ℝ
  pair : ∀ v w, B v w = LegendreFlow.omega L v w
  form : ∀ m v w, (C m).form v w = B (embed m v) (embed m w)
  smooth : ∀ m, SmoothNear (K m) (energy L ∘ (filter m).comp (embed m))

variable {L : Model E Q P W} (S : Scheme L X σ)

def restricted (m : ℕ) := energy L ∘ (S.filter m).comp (S.embed m)

def Stationary (L : Model E Q P W) (U V : ℝ → E) (T : Slab) :=
  (∀ t, t ∈ T.core → L.incl (L.position (V t)) = L.velocity (U t) ∧
    ∀ q, variation L (U t) (q,0) = L.pair (L.momentum (V t)) (L.incl q)) ∧
  ∀ a b : ℝ, (∀ t ∈ uIcc a b, t ∈ T.core) →
    ∀ Y Y' : ℝ → Q, (∀ t ∈ uIcc a b, HasDerivAt Y (Y' t) t) → Y a = 0 → Y b = 0 →
    IntervalIntegrable (fun t => variation L (U t) (Y t,L.incl (Y' t))) volume a b →
    ∫ t in a..b, variation L (U t) (Y t,L.incl (Y' t)) = 0

/-- Conditional on the spatial reduction in Appendix B. In particular
the nonlinear remainder, the translation kernel and positivity have to
be justified for the chosen Sobolev space and Hamiltonian. -/
theorem variational {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω] (μ : Measure Ω) :
    ∃ D : ∀ m, Device (S.C m) (S.K m) (restricted S m),
    ∀ (Z : ∀ m, ℝ → X m) (U V : ℝ → E) (T : Slab)
      (A R : ℕ → ℝ → SpatialEnergy.Op E) (F : ℕ → ℝ → E) (δ : ℕ → ℝ) (b c d : ℝ),
    0 ≤ b → 0 ≤ c → 0 ≤ d → Tendsto δ atTop (𝓝 0) →
    (∀ t, t ∈ T.core → HasDerivAt U (V t) t ∧ ContDiffAt ℝ 1 (energy L) (U t) ∧
      Regular L (U t)) →
    (∀ᶠ m : ℕ in atTop, Trajectory (S.C m) (S.K m) (restricted S m) (Z m) T ∧
      ∀ s, s ∈ T.core → DifferentiableAt ℝ (energy L) (S.filter m (S.embed m (Z m s)))) →
    (∀ᶠ m : ℕ in atTop,
      let e := fun s => S.embed m (Z m s) - U s
      0 ≤ δ m ∧ SpatialEnergy.energy (A m 0) (e 0) ≤ (δ m)^2 ∧
      ∀ s, s ∈ T.closed → HasDerivAt e (F m s) s ∧ HasDerivAt (A m) (R m s) s ∧
        Nonempty (SpatialEnergy.Witness ι Ω μ (S.filter m) (A m s) (R m s)
          (e s) (F m s) b c d m (δ m))) →
    (∀ l : E →L[ℝ] ℝ, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ m : ℕ in atTop, ∀ᶠ J : ℕ in atTop, ∀ t, t ∈ T.closed →
        discrepancy (D m) J (Z m) (l.comp (S.embed m)) (l (U t)) t < ε) ∧
    Stationary L U V T := by
  obtain ⟨D, result⟩ := iterated (E := E) (μ := μ) (ι := ι) S.C S.inverse S.K S.compact
    S.regular (restricted S) S.smooth
  refine ⟨D, ?_⟩
  intro Z U V T A R F δ b c d hb hc hd small reg finite flow
  have ham (t : ℝ) (ht : t ∈ T.core) (w : E) :
      LegendreFlow.omega L (V t) w = fderiv ℝ (energy L) (U t) w := by
    rw [← S.pair]
    exact HamiltonLimit.hamilton S.C S.K S.B (energy L) S.embed S.filter S.form Z U
      ht finite S.op S.approx S.dense hb hc hd small flow (reg t ht).2.1 (reg t ht).1 w
  refine ⟨result S.embed Z U S.filter A R F δ b c d T hb hc hd small ?_,
    fun t ht => euler L (reg t ht).2.2 (ham t ht), ?_⟩
  · filter_upwards [finite, flow] with m path data
    exact ⟨path.1, data⟩
  · intro a b sub Y Y' dy ha hb int
    exact (action L (fun t ht => (reg t (sub t ht)).1) dy ha hb
      (fun t ht => (reg t (sub t ht)).2.2) (fun t ht => ham t (sub t ht)) int).2

end Gravity.Realization
