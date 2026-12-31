module
public import Gravity.GraphCutoff
public import Gravity.TorusDynamical

/-! Quantize one graph measurement per resolution and copy count.
The measurement is chosen before the trajectory. -/
noncomputable section
@[expose] public section
namespace Gravity.GraphApparatus
variable {profile : TorusScheme.Profile} [TorusScheme.Coding profile]
open GraphProtocol GraphPacking GraphInterference GraphCutoff
open TorusModes TorusEmbedding TorusScheme TorusLimit TorusLegendre
open SpinRealization SpinRows SpinContinuum SpinChart Realization Filter
open scoped ComplexInnerProductSpace ComplexConjugate ContDiff Topology

abbrev Spins (m J : ℕ) := Many (Sites m) (rows m * J)
abbrev Reader (ι : Type) := ∀ m J : ℕ, Spins m J → Output ι

variable {ι κ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  {s m J : ℕ} {C : Coefficients}

def Physical (f : Spins m J → Output ι) : Prop :=
  ∃ r : ℕ, ∃ L : Spins m J ≃ₗᵢ[ℂ] SpinLogical.Register (Register ι) (SpinLogical.Rest r),
  ∃ U : Spins m J ≃ₗᵢ[ℂ] Spins m J,
    ∀ v i j, f v i j = SpinLogical.traceEntry (L (U v)) (L (U v)) (slot i) (slot j)

def run (D : Apparatus s C m) (J : ℕ) (x : Modes m) (t : ℝ) : Spins m J :=
  SpinCopy.state D.o (rows m) J D.f (row (chart m) x) t

def Size (ι : Type) [Fintype ι] (m J : ℕ) := 0 < m ∧ 0 < J ∧ 3 * bits ι ≤ rows m * J

def Qualified (R : Reader ι) := ∀ m J, Size ι m J → Physical (R m J)

def Test (D : Apparatus s C m) (ψ : Phase → Row (Register ι)) (A : Slab → ℝ)
    (J : ℕ) (f : Spins m J → Output ι) :=
  Size ι m J → Physical f ∧
    ∀ T Z, Trajectory (chart m) (domain (system s C) s m) (restricted (resolution s C) m) Z T →
    ∀ t, t ∈ T.closed →
    ∀ v : Slot ι → ℂ, ψ (embed s m (Z t)) = pad v → ‖pad v‖ = 1 →
    ∀ i j, ‖f (run D J (Z 0) t) i j - v i * conj (v j)‖ ≤ A T / Real.sqrt (rows m * J : ℕ)

omit [LinearOrder ι] in
theorem finite {D : Apparatus s C m} (l : 0 < m → TorusMeasurement.Logical D)
    {ψ : Phase → Row (Register ι)} (c : ContDiff ℝ ∞ ψ) :
    ∃ A : Slab → ℝ, ∀ J, ∃ f, Test D ψ A J f := by
  by_cases p : 0 < m
  · obtain ⟨A,h⟩ := l p (Register ι) (bits ι) (Fintype.card_fin _) (ref ι) (first ι)
      (ψ ∘ embed s m) (fun _ _ => Eventually.of_forall fun _ =>
        (c.comp (embed s m).contDiff).contDiffAt)
    refine ⟨A,fun J => ?_⟩
    by_cases d : Size ι m J
    · obtain ⟨r,L,U,u⟩ := h J d.2.1 d.2.2
      refine ⟨fun v i j => SpinLogical.traceEntry (L (U v)) (L (U v)) (slot i) (slot j),
        fun _ => ⟨⟨r,L,U,fun _ _ _ => rfl⟩,?_⟩⟩
      intro T Z tr t ht v e n i j
      have b : (ψ ∘ embed s m) (Z t) = pad v := e
      have w := u T Z tr t ht (by rw [b,n]) (by rw [b,perpendicular]) (slot i) (slot j)
      rw [b,placed,placed] at w
      exact w
    exact ⟨0,fun u => (d u).elim⟩
  exact ⟨0,fun _ => ⟨0,fun u => (p u.1).elim⟩⟩

theorem large (ι : Type) [Fintype ι] (p : 0 < m) : ∀ᶠ J in atTop, Size ι m J := by
  filter_upwards [eventually_gt_atTop (3 * bits ι)] with J hJ
  exact ⟨p,by omega,hJ.le.trans (Nat.le_mul_of_pos_left _ (rowPos _))⟩

omit [LinearOrder ι] in
theorem copies {D : Apparatus s C m} {ψ : Phase → Row (Register ι)} {A : Slab → ℝ}
    {R : ∀ J, Spins m J → Output ι} (a : ∀ J, Test D ψ A J (R J))
    (p : 0 < m) {Z : ℝ → Modes m} {t : ℝ} {T : Slab}
    (tr : Trajectory (chart m) (domain (system s C) s m)
      (restricted (resolution s C) m) Z T) (ht : t ∈ T.closed)
    {v : Slot ι → ℂ} (e : ψ (embed s m (Z t)) = pad v) (n : ‖pad v‖ = 1) :
    Tendsto (fun J => R J (run D J (Z 0) t)) atTop (𝓝 (fun i j => v i * conj (v j))) := by
  have l : Tendsto (fun J => rows m * J) atTop atTop :=
    tendsto_atTop_mono (fun J => Nat.le_mul_of_pos_left J (rowPos m)) tendsto_id
  have b : Tendsto (fun J => A T / Real.sqrt (rows m * J : ℕ)) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp l)).const_div_atTop _
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds b
  · exact Eventually.of_forall fun _ => norm_nonneg _
  filter_upwards [large ι p] with J hj using (a J hj).2 _ _ tr t ht v e n i j


def Iterated (D : ∀ m, Apparatus s C m) (R : Reader ι) (init : ∀ m, Modes m)
    (t : ℝ) (ρ : Output ι) : Prop :=
  ∃ ρm : ℕ → Output ι,
    (∀ᶠ m in atTop, Tendsto (fun J => R m J (run (D m) J (init m) t)) atTop (𝓝 (ρm m))) ∧
    Tendsto ρm atTop (𝓝 ρ)

def Measures (D : ∀ m, Apparatus s C m) (R : Reader ι) (N : Net ι κ)
    (a : Setting ι) (P : Phase → Pair κ) (K : Set Phase) :=
  Qualified R ∧ ∀ (Z : ∀ m, ℝ → Modes m) (U : ℝ → Phase) (T : Slab),
    TorusDynamical.FiniteFlow s C Z T → TorusRealization.Spectral s U Z T →
    ∀ t, t ∈ T.closed → U t ∈ K →
      Iterated D R (fun m => Z m 0) t (output N a (P (U t)))

theorem measure {D : ∀ m, Apparatus s C m} (l : ∀ m, 0 < m → TorusMeasurement.Logical (D m))
    {N : Net ι κ} {a : Setting ι} {P : Phase → Pair κ} {K : Set Phase}
    (k : IsCompact K) (h : ∀ x ∈ K, Works N a P x) :
    ∃ R, Measures D R N a P K := by
  obtain ⟨ψ,c,g⟩ := rotation k h
  choose A r using fun m => finite (l m) c
  choose R test using r
  refine ⟨R,fun m J d => (test m J d).1,?_⟩
  intro Z U T tr sp t ht u
  have close : Tendsto (fun m => embed s m (Z m t)) atTop (𝓝 (U t)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [TorusOrders.uniform sp ε hε] with m b
    rw [dist_eq_norm]
    exact b t ht
  refine ⟨fun m => output N a (P (embed s m (Z m t))),?_,?_⟩
  · filter_upwards [tr,eventually_gt_atTop 0,close.eventually (g _ u)] with m path p b
    exact copies (test m) p path ht b.2 (unit b.1)
  · exact (GraphPacking.continuous (h _ u).1).tendsto.comp
      ((h _ u).2.self_of_nhds.continuousAt.tendsto.comp close)

end Gravity.GraphApparatus
