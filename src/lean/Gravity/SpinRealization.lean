module
public import Gravity.SpinSymbol

/-! Realization at fixed spatial resolution. One symbol and one family of
operators work for every trajectory in the specified regular set. -/
noncomputable section
@[expose] public section
namespace Gravity.SpinRealization
open SpinChart SpinWave SpinFourier SpinRows SpinCopy SpinSymbol Complex Set Filter
open scoped ComplexInnerProductSpace ComplexConjugate ContDiff Topology

variable {ι σ V : Type} [Fintype ι] [Fintype σ] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {n : ℕ} (C : Chart V σ n)

def SmoothNear (K : Set V) (H : V → ℝ) :=
  ∀ x ∈ K, ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ H z

def Trajectory (K : Set V) (H : V → ℝ) (Z : ℝ → V) (T : Slab) :=
  ∀ t, t ∈ T.closed → Z t ∈ K ∧ ∃ v, HasDerivAt Z v t ∧
    ∀ w, C.form v w = fderiv ℝ H (Z t) w

def experiment (o : ι → Op (Row σ)) (J : ℕ) (f g : Test ι)
    (Z : ℝ → V) (G : V → ℝ) (t : ℝ) :=
  let ψ := state o n J f (row C (Z 0)) t
  ‖quantize (average o (n*J)) g ψ - G (Z t) • ψ‖

theorem value {o : ι → Op (Row σ)} {g : Test ι} (hg : ∀ y, conj (g y) = g y)
    {G : V → ℝ} {x : V} (rep : Represents C o g G x) :
    g (data o (row C x)) = ↑(G x) := by
  have h := rep.self_of_nhds (by rw [reference, ofReal_im])
  rw [recovered] at h
  rw [← h]
  exact (conj_eq_iff_re.mp (hg _)).symm

theorem forSymbol [Nonempty σ] {o : ι → Op (Row σ)} (ho : ∀ a, IsSelfAdjoint (o a))
    (span : ∀ A : Op (Row σ), IsSelfAdjoint A → A ∈ Submodule.span ℝ (range o))
    (hn : 0 < n) (hΨ : ContDiff ℝ ∞ C.Ψ) {K : Set V} (hk : IsCompact K)
    (regular : ∀ x ∈ K, ‖encode C x‖ < 1)
    {H : V → ℝ} (smooth : SmoothNear K H)
    (f : Test ι) (hf : ∀ y, conj (f y) = f y)
    (rep : ∀ x ∈ K, Represents C o f H x) :
      (∀ J : ℕ, IsSelfAdjoint ((J : ℝ) • quantize (average o (n*J)) f)) ∧
      ∀ G : V → ℝ, SmoothNear K G → ∃ g : Test ι,
        (∀ J : ℕ, IsSelfAdjoint (quantize (average o (n*J)) g)) ∧
        ∀ T : Slab, ∀ ε : ℝ, 0 < ε → ∀ᶠ J : ℕ in atTop,
          ∀ Z, Trajectory C K H Z T → ∀ t, t ∈ T.closed → experiment C o J f g Z G t < ε := by
  obtain ⟨c, law⟩ := SpinExistence.constants ho span
  refine ⟨fun J => IsSelfAdjoint.smul (show IsSelfAdjoint (J : ℝ) from star_trivial _)
    (SpinFourier.hermitian (SpinRows.hermitian ho _) f hf), fun G hG => ?_⟩
  obtain ⟨g, hg, _, out⟩ := SpinSymbol.symbol C span hΨ hk regular hG
  refine ⟨g, fun J => SpinFourier.hermitian (SpinRows.hermitian ho _) g hg, fun T ε hε => ?_⟩
  let L := ∑ a, ‖o a‖
  have hl : 0 ≤ L := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have op (a : ι) : ‖o a‖ ≤ L := Finset.single_le_sum (fun i _ => norm_nonneg (o i))
    (Finset.mem_univ a)
  have r := SpinLimit.rateLimit (readCost g * (2*L)) (driftCost f (scaled n c) L) T.radius
  have step := tendsto_atTop_mono (f := id) (g := fun J : ℕ => n*J)
    (fun j => Nat.le_mul_of_pos_left j hn) tendsto_id
  filter_upwards [eventually_gt_atTop 0, (r.comp step).eventually (gt_mem_nhds hε)]
    with J hj hJ
  intro Z path t ht
  have ode (s : ℝ) (hs : s ∈ T.closed) (a : ι) :
      HasDerivAt (fun u => coordinates o (row C (Z u)) a)
        (field f (scaled n c) (coordinates o (row C (Z s))) a) s := by
    obtain ⟨mem, v, dz, ham⟩ := path s hs
    exact canonical C ho law dz (regular _ mem)
      ((smooth _ mem).self_of_nhds.differentiableAt (by simp)) ham (rep _ mem) a
  have e := projectedEstimate (q := fun s => row C (Z s)) ho law hn hj hf g
    (fun s hs => chartUnit C (regular _ (path s hs).1)) ode hl op t ht
  have eq := value C hg (out _ (path t ht).1)
  unfold data at eq
  simp only [error, eq, Complex.coe_smul] at e
  exact e.trans_lt hJ

theorem fixed [Nonempty σ] {o : ι → Op (Row σ)} (ho : ∀ a, IsSelfAdjoint (o a))
    (span : ∀ A : Op (Row σ), IsSelfAdjoint A → A ∈ Submodule.span ℝ (range o))
    (hn : 0 < n) (hΨ : ContDiff ℝ ∞ C.Ψ) {K : Set V} (hk : IsCompact K)
    (regular : ∀ x ∈ K, ‖encode C x‖ < 1)
    {H : V → ℝ} (smooth : SmoothNear K H) :
    ∃ f : Test ι, (∀ x ∈ K, Represents C o f H x) ∧
      (∀ J : ℕ, IsSelfAdjoint ((J : ℝ) • quantize (average o (n*J)) f)) ∧
      ∀ G : V → ℝ, SmoothNear K G → ∃ g : Test ι,
        (∀ J : ℕ, IsSelfAdjoint (quantize (average o (n*J)) g)) ∧
        ∀ T : Slab, ∀ ε : ℝ, 0 < ε → ∀ᶠ J : ℕ in atTop,
          ∀ Z, Trajectory C K H Z T → ∀ t, t ∈ T.closed → experiment C o J f g Z G t < ε := by
  obtain ⟨f, hf, _, rep⟩ := SpinSymbol.symbol C span hΨ hk regular smooth
  exact ⟨f, rep, forSymbol C ho span hn hΨ hk regular smooth f hf rep⟩

/-- A real basis of the Hermitian operators supplies the row observables. -/
theorem basis (σ : Type) [Fintype σ] :
    ∃ m : ℕ, ∃ o : Fin m → Op (Row σ), (∀ i, IsSelfAdjoint (o i)) ∧ LinearIndependent ℝ o ∧
      ∀ A : Op (Row σ), IsSelfAdjoint A → A ∈ Submodule.span ℝ (range o) := by
  let S := selfAdjoint.submodule ℝ (Op (Row σ))
  let : FiniteDimensional ℝ (Op (Row σ)) := FiniteDimensional.trans ℝ ℂ _
  let b := Module.finBasis ℝ S
  refine ⟨_, fun i => S.subtype (b i), fun i => (b i).property, b.linearIndependent.map' S.subtype (Submodule.ker_subtype S), fun A hA => ?_⟩
  let a : S := ⟨A, hA⟩
  apply (Submodule.mem_span_range_iff_exists_fun ℝ).mpr
  refine ⟨fun i => b.repr a i, ?_⟩
  have h := congrArg S.subtype (b.sum_repr a)
  simp only [map_sum, map_smul] at h
  exact h

end Gravity.SpinRealization
