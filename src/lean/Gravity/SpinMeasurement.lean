module
public import Gravity.SpinRotation
public import Gravity.SpinContinuum

/-! A matrix-valued Schwartz symbol on row expectations gives a fixed
isometry on the symmetric sector. It acts on the same state as the
quantized Hamiltonian, including at nonzero times. -/
noncomputable section
@[expose] public section
namespace Gravity.SpinMeasurement
open SpinWave SpinFourier SpinRows SpinCopy SpinRotation SpinLogical SpinSymmetry
open SpinRealization SpinChart SpinContinuum Complex MeasureTheory
open scoped ComplexInnerProductSpace ComplexConjugate FourierTransform

variable {ι α σ : Type} [Fintype ι] [Fintype α] [Fintype σ] [Nonempty σ]
  {o : ι → Op (Row σ)} {N n J b : ℕ}

theorem negativeAdjoint {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {O : ι → Op E} (ho : ∀ a, IsSelfAdjoint (O a))
    (f g : Test ι) (h : ∀ y, conj (f y) = -g y) :
    star (quantize O f) = -quantize O g := by
  have ref (w : Space ι) : conj ((𝓕 f) w) = -(𝓕 g) (-w) := by
    rw [SchwartzMap.fourier_coe,SchwartzMap.fourier_coe,Real.fourier_eq,Real.fourier_eq,
      ← integral_conj,← integral_neg]
    apply integral_congr_ae
    filter_upwards with y
    simp [Circle.smul_def,Real.fourierChar_apply,← Complex.exp_conj,h,map_ofNat]
  have neg (w : Space ι) : SpinWave.wave O (freq (-w)) = -SpinWave.wave O (freq w) := by
    simp [SpinWave.wave,freq]
  let S : Op E ≃L[ℝ] Op E := starL ℝ
  change S (∫ w, kernel O f w) = -(∫ w, kernel O g w)
  rw [← S.integral_comp_comm,← integral_neg_eq_self (kernel O g),← integral_neg]
  apply integral_congr_ae
  filter_upwards with w
  change star (kernel O f w) = _
  rw [kernel,star_smul,NormedSpace.star_exp,SpinWave.skew ho,Complex.star_def,ref,
    kernel,neg,neg_smul]

def entry (ho : ∀ a, IsSelfAdjoint (o a)) (N : ℕ) (g : Test ι) : Op (sector σ N) :=
  (quantize (average o N) g).restrict (fun v hv p =>
    (DFunLike.congr_fun (quantized ho p g).eq v).trans (congrArg _ (hv p)))

structure Symbol (ι α : Type) [Fintype ι] where
  test : α → α → Test ι
  skew : ∀ i j y, conj (test i j y) = -test j i y

omit [Fintype α] in
theorem adjoint (ho : ∀ a, IsSelfAdjoint (o a)) (N : ℕ) (F : Symbol ι α) (i j : α) :
    star (entry ho N (F.test i j)) = -entry ho N (F.test j i) := by
  symm
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  have h := negativeAdjoint (SpinRows.hermitian ho N) _ _ (F.skew i j)
  change ⟪(-quantize (average o N) (F.test j i)) x.val,y.val⟫ =
    ⟪x.val,quantize (average o N) (F.test i j) y.val⟫
  rw [← h,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left]

def read (ho : ∀ a, IsSelfAdjoint (o a)) (N : ℕ) (F : Symbol ι α)
    (u : Row α) (hu : ‖u‖ = 1) : sector σ N →ₗᵢ[ℂ] Register α (sector σ N) :=
  rotate (block (fun i j => entry ho N (F.test i j)))
    (SpinRotation.skew _ (adjoint ho N F)) u hu

def input (ho : ∀ a, IsSelfAdjoint (o a)) (n J : ℕ) (f : Test ι)
    (q : Row σ) (t : ℝ) : sector σ (n*J) :=
  ⟨state o n J f q t,evolved ho n J f q t⟩

def cost (F : Symbol ι α) (n : ℕ) (f : Test ι) (c : ι → ι → ι → ℝ) (L : ℝ) (T : Slab) :=
  Real.pi * ∑ i, ∑ j, (readCost (F.test i j) * (2*L)) * Real.exp (driftCost f (scaled n c) L*T.radius)

theorem estimate {c : ι → ι → ι → ℝ} (ho : ∀ a, IsSelfAdjoint (o a)) (law : LieLaw o 1 c)
    (hn : 0 < n) (hj : 0 < J) {f : Test ι} (hf : ∀ y, conj (f y) = f y)
    (F : Symbol ι α) {q : ℝ → Row σ} {T : Slab} {L : ℝ} (unit : ∀ s, s ∈ T.closed → ‖q s‖ = 1)
    (ode : ∀ s, s ∈ T.closed → ∀ a, HasDerivAt (fun u => coordinates o (q u) a)
      (field f (scaled n c) (coordinates o (q s)) a) s)
    (hl : 0 ≤ L) (op : ∀ a, ‖o a‖ ≤ L)
    (t : ℝ) (ht : t ∈ T.closed) (u w : Row α) (hu : ‖u‖ = 1)
    (hw : ‖w‖ = 1) (orth : ⟪u,w⟫ = 0)
    (rep : ∀ i j, F.test i j (point (coordinates o (q t))) = plane u w i j) :
    let v := input ho n J f (q 0) t
    ‖read ho (n*J) F u hu v - product w v‖ ≤ cost F n f c L T / Real.sqrt (n*J : ℕ) := by
  dsimp only
  refine (deviation _ (adjoint ho (n*J) F) _ _ _ hu hw orth).trans ?_
  rw [cost,mul_div_assoc,Finset.sum_div]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) Real.pi_pos.le
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← rep i j]
  exact projectedEstimate ho law hn hj hf (F.test i j) unit ode hl op t ht


open Filter Set SpinSymbol
open scoped ContDiff Topology
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {C : Chart V σ n}
  {K : Set V} {H : V → ℝ}

def antisymmetric (A B : α → α → Test ι)
    (ha : ∀ i j y, conj (A i j y) = A i j y)
    (hb : ∀ i j y, conj (B i j y) = B i j y) : Symbol ι α where
  test i j := A i j - A j i + I • (B i j + B j i)
  skew i j y := by
    simp [ha,hb]
    ring

omit [Nonempty σ] in
theorem construct (D : Device C K H) (hΨ : ContDiff ℝ ∞ C.Ψ) (hk : IsCompact K)
    (regular : ∀ x ∈ K, ‖encode C x‖ < 1) (u : Row α) (ψ : V → Row α)
    (smooth : ∀ x ∈ K, ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ ψ z) :
    ∃ F : Symbol (Fin D.m) α,
      ∀ x ∈ K, ∀ i j, F.test i j (data D.o (row C x)) = plane u (ψ x) i j := by
  let P := fun i j x => ψ x i * conj (u j)
  have hs (i j : α) (x : V) (hx : x ∈ K) : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ (P i j) z := by
    filter_upwards [smooth x hx] with z hz
    exact ((((PiLp.proj 2 (𝕜 := ℂ) (fun _ : α => ℂ) i).restrictScalars ℝ).contDiff.contDiffAt.comp
      z hz).mul contDiffAt_const)
  have r (i j : α) : SmoothNear K (fun x => (P i j x).re) := by
    intro x hx
    filter_upwards [hs i j x hx] with z hz
    exact reCLM.contDiff.contDiffAt.comp z hz
  have m (i j : α) : SmoothNear K (fun x => (P i j x).im) := by
    intro x hx
    filter_upwards [hs i j x hx] with z hz
    exact imCLM.contDiff.contDiffAt.comp z hz
  choose A ha _ ea using fun i j => SpinSymbol.symbol C D.span hΨ hk regular (r i j)
  choose B hb _ eb using fun i j => SpinSymbol.symbol C D.span hΨ hk regular (m i j)
  refine ⟨antisymmetric A B ha hb,fun x hx i j => ?_⟩
  have a (k l : α) := value C (ha k l) (ea k l x hx)
  have b (k l : α) := value C (hb k l) (eb k l x hx)
  have e := Complex.re_add_im (P i j x)
  have g := congrArg (conj : ℂ → ℂ) (Complex.re_add_im (P j i x))
  simp only [map_add,map_mul,conj_ofReal,conj_I] at g
  have p : conj (P j i x) = u i * conj (ψ x j) := by simp [P,mul_comm]
  rw [p] at g
  simp [antisymmetric,a,b]
  rw [plane,← g]
  change _ = P i j x - _
  linear_combination e


/-- The unitary depends on the chosen observable and copy number, but
neither on the initial condition nor on the observation time. -/
theorem apparatus (D : Device C K H) (hn : 0 < n) (hΨ : ContDiff ℝ ∞ C.Ψ)
    (hk : IsCompact K) (regular : ∀ x ∈ K, ‖encode C x‖ < 1) (smooth : SmoothNear K H)
    (hd : 2 ≤ Fintype.card σ) (even : 2 ∣ Fintype.card σ)
    (labels : Fintype.card α = 2^b) (u : Row α) (hu : ‖u‖ = 1)
    (ψ : V → Row α) (obs : ∀ x ∈ K, ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ ψ z) :
    ∃ F : Symbol (Fin D.m) α, ∃ A : Slab → ℝ, ∀ J : ℕ, 0 < J → 3*b ≤ n*J →
      ∃ r : ℕ, ∃ R : Many σ (n*J) ≃ₗᵢ[ℂ] Register α (Rest r),
      ∃ U : Many σ (n*J) ≃ₗᵢ[ℂ] Many σ (n*J),
        (∀ x y : sector σ (n*J), traceEntry (R (U x)) (R (U y)) =
          traceEntry (read D.ho (n*J) F u hu x) (read D.ho (n*J) F u hu y)) ∧
        ∀ T Z, Trajectory C K H Z T → ∀ t, t ∈ T.closed →
          ‖ψ (Z t)‖ = 1 → ⟪u,ψ (Z t)⟫ = 0 →
          let v := input D.ho n J D.f (row C (Z 0)) t
          ‖read D.ho (n*J) F u hu v - product (ψ (Z t)) v‖ ≤
            A T / Real.sqrt (n*J : ℕ) := by
  obtain ⟨F,rep⟩ := construct D hΨ hk regular u ψ obs
  obtain ⟨c,law⟩ := SpinExistence.constants D.ho D.span
  let L := ∑ a, ‖D.o a‖
  have hl : 0 ≤ L := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have op (a : Fin D.m) : ‖D.o a‖ ≤ L :=
    Finset.single_le_sum (fun i _ => norm_nonneg (D.o i)) (Finset.mem_univ a)
  refine ⟨F,cost F n D.f c L,fun J hj large => ?_⟩
  obtain ⟨r,R,U,h⟩ := reduced hd even labels large (read D.ho (n*J) F u hu)
  refine ⟨r,R,U,h,fun T Z path t ht hw orth => ?_⟩
  let q := fun s => row C (Z s)
  have unit (s : ℝ) (hs : s ∈ T.closed) : ‖q s‖ = 1 := chartUnit C (regular _ (path s hs).1)
  have ode (s : ℝ) (hs : s ∈ T.closed) (a : Fin D.m) :
      HasDerivAt (fun r => coordinates D.o (q r) a)
        (field D.f (scaled n c) (coordinates D.o (q s)) a) s := by
    obtain ⟨mem,v,dz,ham⟩ := path s hs
    exact canonical C D.ho law dz (regular _ mem)
      ((smooth _ mem).self_of_nhds.differentiableAt (by simp)) ham (D.rep _ mem) a
  exact estimate D.ho law hn hj D.hf F unit ode hl op t ht u (ψ (Z t)) hu hw orth
    (rep _ (path t ht).1)

end Gravity.SpinMeasurement
