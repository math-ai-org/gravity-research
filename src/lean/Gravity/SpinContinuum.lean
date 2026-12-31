module
public import Gravity.SpinStandard
public import Gravity.SpatialEnergy

/-! Iterated convergence against a fixed continuous linear test. The
differentiated spatial equation and its regularity bounds are inputs.
The device is chosen before the initial data, interval and tolerance. -/
noncomputable section
@[expose] public section
namespace Gravity.SpinContinuum
open SpinWave SpinFourier SpinRows SpinCopy SpinChart SpinRealization Set Filter Complex
open scoped ContDiff ComplexConjugate Topology

variable {σ V E : Type} [Fintype σ] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

structure Device (C : Chart V σ n) (K : Set V) (H : V → ℝ) where
  m : ℕ
  o : Fin m → Op (Row σ)
  ho : ∀ a, IsSelfAdjoint (o a)
  independent : LinearIndependent ℝ o
  span : ∀ A : Op (Row σ), IsSelfAdjoint A → A ∈ Submodule.span ℝ (range o)
  f : Test (Fin m)
  hf : ∀ y, conj (f y) = f y
  symbol : SpinSymbol.Extension C o K H f
  rep : ∀ x ∈ K, Represents C o f H x
  test : (V →L[ℝ] ℝ) → Test (Fin m)
  realTest : ∀ L y, conj (test L y) = test L y
  readout : ∀ L : V →L[ℝ] ℝ, SpinSymbol.Extension C o K L (test L)
  out : ∀ L x, x ∈ K → Represents C o (test L) L x

theorem construct (C : Chart V σ n) (hΨ : ContDiff ℝ ∞ C.Ψ)
    {K : Set V} (hk : IsCompact K) (regular : ∀ x ∈ K, ‖encode C x‖ < 1)
    {H : V → ℝ} (smooth : SmoothNear K H) : Nonempty (Device C K H) := by
  obtain ⟨m, o, ho, ind, span⟩ := basis σ
  obtain ⟨f, hf, ext, rep⟩ := SpinSymbol.symbol C span hΨ hk regular smooth
  have linear (L : V →L[ℝ] ℝ) : SmoothNear K L :=
    fun _ _ => Eventually.of_forall fun _ => L.contDiff.contDiffAt
  choose g hg spec out using fun L => SpinSymbol.symbol C span hΨ hk regular (linear L)
  exact ⟨⟨m, o, ho, ind, span, f, hf, ext, rep, g, hg, spec, out⟩⟩

variable {C : Chart V σ n} {K : Set V} {H : V → ℝ}

def discrepancy (D : Device C K H) (J : ℕ) (Z : ℝ → V)
    (L : V →L[ℝ] ℝ) (z t : ℝ) :=
  let ψ := state D.o n J D.f (row C (Z 0)) t
  ‖quantize (average D.o (n*J)) (D.test L) ψ - z • ψ‖

theorem compare [Nonempty σ] (D : Device C K H) (hn : 0 < n)
    (regular : ∀ x ∈ K, ‖encode C x‖ < 1) (smooth : SmoothNear K H)
    {T : Slab} {Z : ℝ → V} (path : Trajectory C K H Z T) (L : V →L[ℝ] ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J : ℕ in atTop, ∀ t, t ∈ T.closed → ∀ z : ℝ,
      discrepancy D J Z L z t < ε + |L (Z t) - z| := by
  let q := fun s => row C (Z s)
  obtain ⟨c, law⟩ := SpinExistence.constants D.ho D.span
  have unit (s : ℝ) (hs : s ∈ T.closed) : ‖q s‖ = 1 := chartUnit C (regular _ (path s hs).1)
  have ode (s : ℝ) (hs : s ∈ T.closed) (a : Fin D.m) :
      HasDerivAt (fun u => coordinates D.o (q u) a)
        (field D.f (scaled n c) (coordinates D.o (q s)) a) s := by
    obtain ⟨mem, v, dz, ham⟩ := path s hs
    exact canonical C D.ho law dz (regular _ mem)
      ((smooth _ mem).self_of_nhds.differentiableAt (by simp)) ham (D.rep _ mem) a
  filter_upwards [projectedLimit D.ho law hn D.hf (D.test L) unit ode hε] with J hj
  intro t ht z
  let ψ := state D.o n J D.f (q 0) t
  have norm : ‖ψ‖ = 1 := (isometry
    (generatorSkew (SpinRows.hermitian D.ho _) D.f D.hf _) _ _).trans
      (normalized (unit 0 T.zero) _)
  have e := hj t ht
  have eq := value C (D.realTest L) (D.out L _ (path t ht).1)
  change D.test L (point (coordinates D.o (q t))) = ↑(L (Z t)) at eq
  simp only [error, eq, Complex.coe_smul] at e
  refine (norm_sub_le_norm_sub_add_norm_sub _ (L (Z t) • ψ) _).trans_lt ?_
  refine add_lt_add_of_lt_of_le e ?_
  change ‖L (Z t) • ψ - z • ψ‖ ≤ _
  rw [← sub_smul, norm_smul, norm, mul_one, Real.norm_eq_abs]

def rows (M : ℕ) := 8*M + 2

theorem iterated [CompleteSpace E] {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω}
    {X τ : ℕ → Type} [∀ M, NormedAddCommGroup (X M)] [∀ M, NormedSpace ℝ (X M)]
    [∀ M, Fintype (τ M)] [∀ M, Nonempty (τ M)]
    (chart : ∀ M, Chart (X M) (τ M) (rows M)) (hΨ : ∀ M, ContDiff ℝ ∞ (chart M).Ψ)
    (region : ∀ M, Set (X M)) (compact : ∀ M, IsCompact (region M))
    (regular : ∀ M x, x ∈ region M → ‖encode (chart M) x‖ < 1)
    (ham : ∀ M, X M → ℝ) (smooth : ∀ M, SmoothNear (region M) (ham M)) :
    ∃ devices : ∀ M, Device (chart M) (region M) (ham M),
    ∀ (embed : ∀ M, X M →L[ℝ] E) (Z : ∀ M, ℝ → X M) (U : ℝ → E)
      (P : ℕ → SpatialEnergy.Op E) (A R : ℕ → ℝ → SpatialEnergy.Op E)
      (W : ℕ → ℝ → E) (δ : ℕ → ℝ) (B c d : ℝ) (T : Slab),
    0 ≤ B → 0 ≤ c → 0 ≤ d → Tendsto δ atTop (𝓝 0) →
    (∀ᶠ M : ℕ in atTop,
      let e := fun t => embed M (Z M t) - U t
      Trajectory (chart M) (region M) (ham M) (Z M) T ∧
      0 ≤ δ M ∧ SpatialEnergy.energy (A M 0) (e 0) ≤ (δ M)^2 ∧
      ∀ s, s ∈ T.closed → HasDerivAt e (W M s) s ∧ HasDerivAt (A M) (R M s) s ∧
        Nonempty (SpatialEnergy.Witness ι Ω μ (P M) (A M s) (R M s) (e s) (W M s) B c d M (δ M))) →
    ∀ L : E →L[ℝ] ℝ, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ M : ℕ in atTop, ∀ᶠ J : ℕ in atTop, ∀ t, t ∈ T.closed →
        discrepancy (devices M) J (Z M) (L.comp (embed M)) (L (U t)) t < ε := by
  let D := fun M => Classical.choice
    (construct (chart M) (hΨ M) (compact M) (regular M) (smooth M))
  refine ⟨D, ?_⟩
  intro embed Z U P A R W δ B c d T hb hc hd small flow L ε hε
  let k := Real.sqrt (2 * Real.exp ((SpatialEnergy.exponent ι B c d + 1)*T.radius))
  have lim : Tendsto (fun M => ‖L‖ * (δ M * k)) atTop (𝓝 0) := by
    simpa using (small.mul_const k).const_mul ‖L‖
  filter_upwards [eventually_gt_atTop 0, flow, lim.eventually (gt_mem_nhds (half_pos hε))]
    with M hm data hs
  obtain ⟨path, hδ, init, reg⟩ := data
  filter_upwards [compare (D M) (show 0 < rows M by unfold rows; omega)
    (regular M) (smooth M) path (L.comp (embed M)) (half_pos hε)] with J hj
  intro t ht
  have est := SpatialEnergy.uniformWitness (by exact_mod_cast hm : (0:ℝ) < M) hb hc hd hδ init
    (fun s h => (reg s h).1) (fun s h => (reg s h).2.1)
    (fun s h => Classical.choice (reg s h).2.2) t ht
  refine (hj t ht (L (U t))).trans ?_
  change ε/2 + |L (embed M (Z M t)) - L (U t)| < ε
  rw [← map_sub, ← Real.norm_eq_abs]
  have bound := (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left est (norm_nonneg _))
  have lt := bound.trans_lt hs
  linarith

end Gravity.SpinContinuum
