module
public import Gravity.SpinChart
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Construction of a common symbol on a compact regular set. Hermitian
expectations recover the reference column of the rank-one density matrix.
The extension is fixed before choosing a trajectory or a copy count. -/
noncomputable section
@[expose] public section
namespace Gravity.SpinSymbol
open SpinChart SpinWave SpinFourier SpinRows SpinCopy Complex Set Filter Metric
open scoped ComplexInnerProductSpace ComplexConjugate ContDiff Topology
variable {ι σ : Type} [Fintype σ] [Fintype ι]

theorem realEntry {o : ι → Op (Row σ)}
    (span : ∀ A : Op (Row σ), IsSelfAdjoint A → A ∈ Submodule.span ℝ (range o))
    (A : Op (Row σ)) :
    ∃ l : Space ι →L[ℝ] ℝ, ∀ w, l (point (coordinates o w)) = ⟪w,A w⟫.re := by
  have herm : IsSelfAdjoint (A + star A) := by
    unfold IsSelfAdjoint
    rw [star_add, star_star, add_comm]
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (span _ herm)
  let l : Space ι →ₗ[ℝ] ℝ := {
    toFun := fun y => (∑ i, r i * y i) / 2
    map_add' := fun u v => by simp [mul_add,Finset.sum_add_distrib,add_div]
    map_smul' := fun a u => by
      simp only [PiLp.smul_apply,smul_eq_mul,RingHom.id_apply,← mul_div_assoc,
        Finset.mul_sum,mul_left_comm] }
  refine ⟨l.toContinuousLinearMap, fun w => ?_⟩
  change (∑ i, r i * expect (o i) w) / 2 = _
  rw [← linearExpect, hr, expect]
  change ⟪w,A w + star A w⟫.re / 2 = _
  rw [inner_add_right, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    ← inner_conj_symm (A w) w, add_re, conj_re]
  ring

theorem entry {o : ι → Op (Row σ)}
    (span : ∀ A : Op (Row σ), IsSelfAdjoint A → A ∈ Submodule.span ℝ (range o))
    (A : Op (Row σ)) :
    ∃ l : Space ι →L[ℝ] ℂ, ∀ w, l (point (coordinates o w)) = ⟪w,A w⟫ := by
  obtain ⟨r, er⟩ := realEntry span A
  obtain ⟨s, es⟩ := realEntry span ((-I) • A)
  refine ⟨ofRealCLM.comp r + I • ofRealCLM.comp s,fun w => ?_⟩
  change ↑(r _) + I * ↑(s _) = _
  rw [mul_comm I]
  rw [er, es]
  change ↑⟪w,A w⟫.re + ↑⟪w,(-I) • A w⟫.re * I = _
  rw [inner_smul_right, neg_mul, neg_re, I_mul_re, neg_neg, re_add_im]

theorem column {o : ι → Op (Row σ)}
    (span : ∀ A : Op (Row σ), IsSelfAdjoint A → A ∈ Submodule.span ℝ (range o))
    (e : Row σ) :
    ∃ L : Space ι →L[ℝ] Row σ,
      ∀ w, L (point (coordinates o w)) = ⟪w,e⟫ • w := by
  let b := EuclideanSpace.basisFun σ ℂ
  choose l eq using fun i => entry span ((innerSL ℂ (b i)).smulRight e)
  have h : ContDiff ℝ ∞ (fun y => WithLp.toLp 2 fun i => l i y) :=
    (contDiff_piLp 2).mpr fun i => (l i).contDiff
  let L : Space ι →ₗ[ℝ] Row σ := {
    toFun := fun y => WithLp.toLp 2 fun i => l i y
    map_add' := fun x y => PiLp.ext fun i => map_add (l i) x y
    map_smul' := fun a x => PiLp.ext fun i => map_smul (l i) a x }
  refine ⟨⟨L,h.continuous⟩,fun w => ?_⟩
  refine PiLp.ext fun i => ?_
  change l i _ = ⟪w,e⟫ * w i
  rw [eq]
  change ⟪w, ⟪b i,w⟫ • e⟫ = _
  classical
  rw [inner_smul_right, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left,
    map_one, one_mul, mul_comm]

def Cut (K U : Set (Space ι)) :=
  ∃ b : Space ι → ℝ, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧
    (∀ x ∈ K, ∀ᶠ y in 𝓝 x, b y = 1) ∧ (∀ x ∉ U, ∀ᶠ y in 𝓝 x, b y = 0)

theorem cutoff {K U : Set (Space ι)} (hk : IsCompact K) (hu : IsOpen U) (sub : K ⊆ U) :
    Cut K U := by
  apply hk.induction_on (p := fun s => Cut s U)
  · exact ⟨0, contDiff_const, HasCompactSupport.zero, fun _ h => h.elim,
      fun _ _ => Eventually.of_forall fun _ => rfl⟩
  · intro a b ab hb
    obtain ⟨f, hf, hfc, one, zero⟩ := hb
    exact ⟨f, hf, hfc, fun x hx => one x (ab hx), zero⟩
  · intro a b ha hb
    obtain ⟨f, hf, hfc, f1, f0⟩ := ha
    obtain ⟨g, hg, hgc, g1, g0⟩ := hb
    refine ⟨f+g-f*g, (hf.add hg).sub (hf.mul hg), (hfc.add hgc).sub hfc.mul_right, ?_, ?_⟩
    · intro x hx
      rcases hx with h | h
      · filter_upwards [f1 x h] with y hy
        simp [hy]
      · filter_upwards [g1 x h] with y hy
        simp [hy]
    · intro x hx
      filter_upwards [f0 x hx, g0 x hx] with y hy hz
      simp [hy,hz]
  · intro x hx
    have h := sub hx
    · obtain ⟨r, hr, subr⟩ := nhds_basis_closedBall.mem_iff.mp (hu.mem_nhds h)
      let b : ContDiffBump x := ⟨r/2, r, half_pos hr, half_lt_self hr⟩
      refine ⟨ball x b.rIn, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ b.rIn_pos),
        ⟨b, b.contDiff, b.hasCompactSupport,
          fun _ hy => b.eventuallyEq_one_of_mem_ball hy, fun y hy => ?_⟩⟩
      exact notMem_tsupport_iff_eventuallyEq.mp (by rw [b.tsupport_eq]; exact fun k => hy (subr k))

theorem extension {K U : Set (Space ι)} (hk : IsCompact K) (hu : IsOpen U) (sub : K ⊆ U)
    {g : Space ι → ℝ} (smooth : ∀ x ∈ U, ContDiffAt ℝ ∞ g x) :
    ∃ f : Test ι, (∀ y, conj (f y) = f y) ∧ HasCompactSupport f ∧
      ∀ x ∈ K, ∀ᶠ y in 𝓝 x, (f y).re = g y := by
  obtain ⟨b, hb, hc, one, zero⟩ := cutoff hk hu sub
  have h : ContDiff ℝ ∞ (b*g) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ U
    · exact hb.contDiffAt.mul (smooth x hx)
    refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [zero x hx] with y hy
    simp [hy]
  have compact : HasCompactSupport (fun y => Complex.ofReal ((b*g) y)) :=
    (hc.mul_right (f' := g)).comp_left (g := Complex.ofReal) (by simp)
  refine ⟨compact.toSchwartzMap (ofRealCLM.contDiff.comp h),
    fun y => Complex.conj_ofReal _, compact, fun x hx => ?_⟩
  filter_upwards [one x hx] with y hy
  change (↑(b y * g y) : ℂ).re = _
  simp [hy]

def data (o : ι → Op (Row σ)) (w : Row σ) := point (coordinates o w)
def probability (e : Row σ) (L : Space ι → Row σ) (y : Space ι) := ⟪e,L y⟫.re
def recover (e : Row σ) (L : Space ι → Row σ) (y : Space ι) :=
  (Real.sqrt (probability e L y))⁻¹ • L y

theorem dataContinuous (o : ι → Op (Row σ)) : Continuous (data o) := by
  apply (contDiff_piLp 2 (𝕜 := ℝ) (n := 1)).mpr _ |>.continuous
  intro a
  exact reCLM.contDiff.comp (ContDiff.inner ℂ contDiff_id ((o a).restrictScalars ℝ).contDiff)

omit [Fintype ι] in
theorem onSlice {e w : Row σ} {L : Space ι → Row σ} {o : ι → Op (Row σ)}
    (col : ∀ v, L (point (coordinates o v)) = ⟪v,e⟫ • v)
    (pos : 0 < ⟪e,w⟫.re) (phase : ⟪e,w⟫.im = 0) :
    0 < probability e L (data o w) ∧ recover e L (data o w) = w := by
  have h : ⟪w,e⟫ = ↑⟪e,w⟫.re := by
    rw [← inner_conj_symm w e, conj_eq_iff_im.mpr phase,
      conj_eq_iff_re.mp (conj_eq_iff_im.mpr phase)]
  have eq : probability e L (data o w) = ⟪e,w⟫.re^2 := by
    rw [probability, data, col, inner_smul_right, h]
    simp [mul_re, sq]
  rw [recover, eq, Real.sqrt_sq pos.le, data, col, h, Complex.coe_smul,
    inv_smul_smul₀ pos.ne']
  exact ⟨by positivity, rfl⟩

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ} (C : Chart V σ n)

theorem rowContinuous : Continuous (row C) := by
  have e : Continuous (encode C) := C.smooth.continuous.comp C.T.continuous
  unfold row
  fun_prop

/-- One smooth extension in the full expectation space. The same linear
column map works at every point of the compact chart. -/
def Extension (o : ι → Op (Row σ)) (K : Set V) (H : V → ℝ) (f : Test ι) :=
  HasCompactSupport f ∧ ∃ L : Space ι →L[ℝ] Row σ,
    (∀ w, L (data o w) = ⟪w,C.e⟫ • w) ∧
    ∀ x ∈ K, ∀ᶠ y in 𝓝 (data o (row C x)),
      0 < probability C.e L y ∧ (f y).re = H (decode C (recover C.e L y))

theorem symbol {o : ι → Op (Row σ)}
    (span : ∀ A : Op (Row σ), IsSelfAdjoint A → A ∈ Submodule.span ℝ (range o))
    (hΨ : ContDiff ℝ ∞ C.Ψ) {K : Set V} (hk : IsCompact K)
    (regular : ∀ x ∈ K, ‖encode C x‖ < 1)
    {H : V → ℝ} (smooth : ∀ x ∈ K, ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ H z) :
    ∃ f : Test ι, (∀ y, conj (f y) = f y) ∧ Extension C o K H f ∧ ∀ x ∈ K, Represents C o f H x := by
  obtain ⟨L, col⟩ := column span C.e
  have hL : ContDiff ℝ ∞ L := L.contDiff
  let P := probability C.e L
  let D := fun y => decode C (recover C.e L y)
  let A := fun x => data o (row C x)
  have cp : ContDiff ℝ ∞ P :=
    reCLM.contDiff.comp (((innerSL ℂ C.e).restrictScalars ℝ).contDiff.comp hL)
  have cd (y : Space ι) (hy : 0 < P y) : ContDiffAt ℝ ∞ D y := by
    have recov : ContDiffAt ℝ ∞ (recover C.e L) y :=
      ((cp.contDiffAt.sqrt hy.ne').inv (Real.sqrt_pos.mpr hy).ne').smul hL.contDiffAt
    exact C.R.contDiff.contDiffAt.comp _
      (hΨ.contDiffAt.comp _ (((project C.e).restrictScalars ℝ).contDiff.contDiffAt.comp _ recov))
  have pos (x : V) (hx : x ∈ K) : 0 < ⟪C.e,row C x⟫.re := by
    rw [reference, ofReal_re, Real.sqrt_pos]
    nlinarith [regular x hx, norm_nonneg (encode C x)]
  let U := interior {y | ContDiffAt ℝ ∞ (H ∘ D) y}
  have sub : A '' K ⊆ U := by
    rintro _ ⟨x, hx, rfl⟩
    have e := onSlice col (pos x hx) (by rw [reference, ofReal_im])
    have px : 0 < P (A x) := e.1
    have dx : D (A x) = x := by unfold D A; rw [e.2, recovered]
    have td : Tendsto D (𝓝 (A x)) (𝓝 x) := by
      have h : Tendsto D (𝓝 (A x)) (𝓝 (D (A x))) := (cd _ px).continuousAt
      rwa [dx] at h
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [td.eventually (smooth x hx), cp.continuous.continuousAt.eventually
      (lt_mem_nhds px)] with y hy p
    exact hy.comp _ (cd y p)
  have compact := hk.image ((dataContinuous o).comp (rowContinuous C))
  obtain ⟨f, hf, hc, matchH⟩ := extension (g := H ∘ D) compact isOpen_interior sub
    (fun _ hy => interior_subset hy)
  refine ⟨f, hf, ⟨hc,L,col,fun x hx => ?_⟩, fun x hx => ?_⟩
  · have px : 0 < P (A x) := (onSlice col (pos x hx) (by rw [reference,ofReal_im])).1
    exact (cp.continuous.continuousAt.eventually (lt_mem_nhds px)).and
      (matchH _ (mem_image_of_mem A hx))
  have pr : Continuous (fun w => ⟪C.e,w⟫.re) :=
    reCLM.continuous.comp (innerSL ℂ C.e).continuous
  have e := matchH _ (mem_image_of_mem A hx)
  unfold Represents
  filter_upwards [(dataContinuous o).continuousAt.eventually e,
    pr.continuousAt.eventually (lt_mem_nhds (pos x hx))] with w eq hw
  intro p
  change (f (data o w)).re = _
  rw [eq]
  change H (decode C (recover C.e L (data o w))) = _
  rw [(onSlice col hw p).2]

end Gravity.SpinSymbol
