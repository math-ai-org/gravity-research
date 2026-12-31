module
public import Gravity.Realization
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Gravity.SpinDecode

/-! Continuation of the finite Hamiltonian flow. The estimates need
only hold on shorter intervals inside a regular neighbourhood. -/
noncomputable section
@[expose] public section
namespace Gravity.Continuation
open SpinExistence SpinRealization SpinChart SpinRows Set Module
open scoped ComplexInnerProductSpace Topology ContDiff

theorem stay {T ρ : ℝ} {f : ℝ → ℝ}
    (cont : ContinuousOn f (Icc (-T) T)) (start : f 0 < ρ)
    (improve : ∀ a, 0 ≤ a → a ≤ T → (∀ s, |s| ≤ a → f s ≤ ρ) →
      ∀ s, |s| ≤ a → f s < ρ) : ∀ t, |t| ≤ T → f t < ρ := by
  intro t ht
  by_contra! bad
  let K := Icc (-T) T ∩ f ⁻¹' Ici ρ
  have compact : IsCompact K := isCompact_Icc.of_isClosed_subset
    (cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  obtain ⟨z, hz, small⟩ := compact.exists_isMinOn ⟨t,abs_le.mp ht,bad⟩ continuous_abs.continuousOn
  have bound : |z| ≤ T := abs_le.mpr hz.1
  have inside (s : ℝ) (hs : |s| ≤ |z|) : f s ≤ ρ := by
    by_contra! big
    let J := uIcc 0 s
    have sub : J ⊆ Icc (-T) T := uIcc_subset_Icc
      (abs_le.mp (by rw [abs_zero]; exact (abs_nonneg _).trans bound)) (abs_le.mp (hs.trans bound))
    have mem : ρ ∈ uIcc (f 0) (f s) := by
      rw [uIcc_of_le (start.trans big).le]
      exact ⟨start.le,big.le⟩
    obtain ⟨y,hy,he⟩ := intermediate_value_uIcc (cont.mono sub) mem
    have lower : |z| ≤ |y| := small (show y ∈ K from ⟨sub hy,he.ge⟩)
    have ne : y ≠ s := by rintro rfl; linarith
    have lt : |y| < |s| := by
      rcases mem_uIcc.mp hy with h | h
      · rw [abs_of_nonneg h.1, abs_of_nonneg (h.1.trans h.2)]
        exact lt_of_le_of_ne h.2 ne
      · rw [abs_of_nonpos h.2, abs_of_nonpos (h.1.trans h.2)]
        exact neg_lt_neg (lt_of_le_of_ne h.1 ne.symm)
    linarith
  exact (improve _ (abs_nonneg z) bound inside z le_rfl).not_ge hz.2

variable {V σ E : Type} [Fintype σ] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

theorem nonsingular (C : Chart V σ n) (v : V) (h : ∀ w, C.form v w = 0) : v = 0 := by
  have a := C.pairing v (Complex.I • C.T v)
  rw [omega, inner_smul_right,inner_self_eq_norm_sq_to_K,h,mul_zero] at a
  simp at a
  have z : C.T v = 0 := by simpa [← Complex.ofReal_pow] using a
  rw [← C.retract v,z,map_zero]

theorem solve (C : Chart V σ n) (I : V →L[ℝ] E) (B : E →L[ℝ] E →L[ℝ] ℝ)
    (pair : ∀ v w, C.form v w = B (I v) (I w)) :
    ∃ J : (V →L[ℝ] ℝ) →L[ℝ] V, ∀ p w, C.form (J p) w = p w := by
  let _ := SpinDecode.finite C
  let A : V →ₗ[ℝ] (V →L[ℝ] ℝ) := {
    toFun := fun v => (B (I v)).comp I
    map_add' := by intro v w; ext x; simp
    map_smul' := by intro r v; ext x; simp }
  have inj : Function.Injective A := by
    apply LinearMap.ker_eq_bot.mp
    refine LinearMap.ker_eq_bot'.mpr (fun v h => nonsingular C v (fun w => ?_))
    rw [pair]
    exact DFunLike.congr_fun h w
  have dim : finrank ℝ V = finrank ℝ (V →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap : (V →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (V →L[ℝ] ℝ)).finrank_eq,
      Module.finrank_linearMap ℝ ℝ]
    simp
  let e := LinearEquiv.ofBijective A
    ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj⟩
  refine ⟨e.symm.toContinuousLinearEquiv.toContinuousLinearMap, fun p w => ?_⟩
  rw [pair]
  exact DFunLike.congr_fun (e.apply_symm_apply p) w

theorem continueOn [CompleteSpace V] {F : V → V} {K : Set V} {x : V} {T : ℝ}
    (compact : IsCompact K) (smooth : ∀ y ∈ K, ContDiffAt ℝ 1 F y) (init : x ∈ K)
    (bound : ∀ a, 0 ≤ a → a ≤ T → ∀ q : ℝ → V, q 0 = x →
      (∀ s, |s| ≤ a → HasDerivAt q (F (q s)) s) → ∀ s, |s| ≤ a → q s ∈ K) :
    ExistsOn F x T := by
  obtain ⟨d,hd,step⟩ := localTime smooth compact
  have run (k : ℕ) : ExistsOn F x (min (k*d) T) := by
    induction k with
    | zero =>
      obtain ⟨q,hq,eq⟩ := step x init
      exact ⟨q,hq,fun s hs => eq s (hs.trans ((min_le_left _ _).trans (by simpa using hd.le)))⟩
    | succ k ih =>
      by_cases h : T ≤ k*d
      · rw [min_eq_right h] at ih
        rwa [min_eq_right (show T ≤ (↑(k+1 : ℕ) : ℝ)*d by push_cast; nlinarith)]
      rw [min_eq_left (le_of_not_ge h)] at ih
      obtain ⟨q,hq,eq⟩ := ih
      have pos : 0 ≤ (k:ℝ)*d := by positivity
      obtain ⟨r,hr,dr⟩ := extend (good := fun y => y ∈ K) hd pos step q hq eq
        (bound _ pos (le_of_not_ge h) q hq eq)
      rw [Nat.cast_succ, add_mul,one_mul]
      exact ⟨r,hr,fun s hs => dr s (hs.trans (min_le_left _ _))⟩
  obtain ⟨k,hk⟩ := exists_nat_gt (T/d)
  simpa [min_eq_right ((div_lt_iff₀ hd).mp hk).le] using run k


open Realization SpinContinuum LegendreFlow Filter
variable {Q P W : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {X τ : ℕ → Type} [∀ m, NormedAddCommGroup (X m)] [∀ m, NormedSpace ℝ (X m)]
  [∀ m, Fintype (τ m)]
  {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {L : Model H Q P W} (S : Scheme L X τ) (μ : MeasureTheory.Measure Ω)

def Estimate (ι : Type) [Fintype ι] (m : ℕ) (e : ℝ → H) (a b c d δ : ℝ)
    (A R : ℝ → SpatialEnergy.Op H) (w : ℝ → H) :=
  0 ≤ δ ∧ SpatialEnergy.energy (A 0) (e 0) ≤ δ^2 ∧
    ∀ t, |t| ≤ a → HasDerivAt e (w t) t ∧ HasDerivAt A (R t) t ∧
      Nonempty (SpatialEnergy.Witness ι Ω μ (S.filter m) (A t) (R t)
        (e t) (w t) b c d m δ)

/-- Only estimates inside the closed tube of radius ρ are needed.
No solution of the finite Hamiltonian equation is given. -/
structure Local (ι : Type) [Fintype ι] (m : ℕ) (x : X m) (U : ℝ → H)
    (T ρ b c d δ : ℝ) : Prop where
  initial : ‖S.embed m x - U 0‖ < ρ
  tube : ∀ t, |t| ≤ T → ∀ y, ‖S.embed m y - U t‖ ≤ ρ → y ∈ S.K m
  diff : ∀ y ∈ S.K m, DifferentiableAt ℝ (energy L) (S.filter m (S.embed m y))
  estimate : ∀ a, 0 ≤ a → a ≤ T → ∀ q : ℝ → X m, q 0 = x →
    Trajectory (S.C m) (S.K m) (restricted S m) q a →
    (∀ s, |s| ≤ a → ‖S.embed m (q s) - U s‖ ≤ ρ) →
    ∃ A R w, Estimate S μ ι m (fun s => S.embed m (q s) - U s) a b c d δ A R w

theorem construct {m : ℕ} {x : X m} {U : ℝ → H} {T ρ b c d δ : ℝ}
    (hm : 0 < m) (pos : 0 < T) (cont : ContinuousOn U (Icc (-T) T))
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (small : δ * Real.sqrt (2 * Real.exp ((SpatialEnergy.exponent ι b c d + 1)*T)) < ρ)
    (data : Local S μ ι m x U T ρ b c d δ) :
    ∃ q A R w, q 0 = x ∧ Trajectory (S.C m) (S.K m) (restricted S m) q T ∧
      Estimate S μ ι m (fun s => S.embed m (q s) - U s) T b c d δ A R w := by
  let _ := SpinDecode.finite (S.C m)
  let _ := FiniteDimensional.completeSpace ℝ (X m)
  obtain ⟨J,solveJ⟩ := solve (S.C m) (S.embed m) S.B (S.form m)
  let F : X m → X m := fun y => J (fderiv ℝ (restricted S m) y)
  have smooth (y : X m) (hy : y ∈ S.K m) : ContDiffAt ℝ 1 F y := by
    have h : ContDiffAt ℝ ∞ (restricted S m) y := (S.smooth m y hy).self_of_nhds
    exact J.contDiff.contDiffAt.comp y (h.fderiv_right (by simp))
  have seed := data.tube 0 (by simpa using pos.le) x data.initial.le
  have inside (a : ℝ) (ha : 0 ≤ a) (aT : a ≤ T) (q : ℝ → X m) (init : q 0 = x)
      (ode : ∀ s, |s| ≤ a → HasDerivAt q (F (q s)) s) :
      ∀ s, |s| ≤ a → ‖S.embed m (q s) - U s‖ < ρ := by
    have cq : ContinuousOn q (Icc (-a) a) :=
      fun s hs => (ode s (abs_le.mpr hs)).continuousAt.continuousWithinAt
    refine stay (f := fun s => ‖S.embed m (q s) - U s‖)
      (((S.embed m).continuous.comp_continuousOn cq).sub
        (cont.mono (Icc_subset_Icc (neg_le_neg aT) aT))).norm
      (by rw [init]; exact data.initial) ?_
    intro r hr ra close
    have rt := ra.trans aT
    have path : Trajectory (S.C m) (S.K m) (restricted S m) q r := fun s hs =>
      ⟨data.tube s (hs.trans rt) _ (close s hs), F (q s), ode s (hs.trans ra), solveJ _⟩
    obtain ⟨A,R,w,hδ,e₀,e⟩ := data.estimate r hr rt q init path close
    intro s hs
    have err := SpatialEnergy.uniformWitness (by exact_mod_cast hm : (0:ℝ) < m) hb hc hd hδ e₀
      (fun s hs => (e s hs).1) (fun s hs => (e s hs).2.1)
      (fun s hs => Classical.choice (e s hs).2.2) s hs
    refine err.trans_lt (lt_of_le_of_lt ?_ small)
    have hk : 0 ≤ SpatialEnergy.exponent ι b c d + 1 := by
      unfold SpatialEnergy.exponent
      positivity
    gcongr
  obtain ⟨q,init,ode⟩ := continueOn (T := T) (S.compact m) smooth seed
    (fun a ha h q init ode s hs => data.tube s (hs.trans h) _ (inside a ha h q init ode s hs).le)
  have close (s : ℝ) (hs : |s| ≤ T) := (inside T pos.le le_rfl q init ode s hs).le
  have path : Trajectory (S.C m) (S.K m) (restricted S m) q T := fun s hs =>
    ⟨data.tube s hs _ (close s hs), F (q s), ode s hs, solveJ _⟩
  obtain ⟨A,R,w,est⟩ := data.estimate T pos.le le_rfl q init path close
  exact ⟨q,A,R,w,init,path,est⟩

/-- The continuation radius may shrink with resolution, provided the
propagated error is eventually smaller than that radius. -/
theorem familyWithRadii {seed : ∀ m, X m} {U : ℝ → H} {T b c d : ℝ} {ρ : ℕ → ℝ} {δ : ℕ → ℝ}
    (pos : 0 < T) (cont : ContinuousOn U (Icc (-T) T))
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (small : ∀ᶠ m in atTop,
      δ m * Real.sqrt (2 * Real.exp ((SpatialEnergy.exponent ι b c d + 1)*T)) < ρ m)
    (data : ∀ᶠ m : ℕ in atTop, Local S μ ι m (seed m) U T (ρ m) b c d (δ m)) :
    ∃ (Z : ∀ m, ℝ → X m) (A R : ℕ → ℝ → SpatialEnergy.Op H) (W' : ℕ → ℝ → H),
      (∀ m, Z m 0 = seed m) ∧
      (∀ᶠ m : ℕ in atTop, Trajectory (S.C m) (S.K m) (restricted S m) (Z m) T ∧
        ∀ s, |s| < T → DifferentiableAt ℝ (energy L) (S.filter m (S.embed m (Z m s)))) ∧
      (∀ᶠ m : ℕ in atTop, Estimate S μ ι m (fun s => S.embed m (Z m s) - U s)
        T b c d (δ m) (A m) (R m) (W' m)) := by
  let k := Real.sqrt (2 * Real.exp ((SpatialEnergy.exponent ι b c d + 1)*T))
  let ok := fun m => 0 < m ∧ δ m * k < ρ m ∧ Local S μ ι m (seed m) U T (ρ m) b c d (δ m)
  have good : ∀ᶠ m in atTop, ok m :=
    (eventually_gt_atTop 0).and (small.and data)
  have run (m : ℕ) : ∃ (q : ℝ → X m), ∃ A R w, q 0 = seed m ∧
      (ok m → Trajectory (S.C m) (S.K m) (restricted S m) q T ∧
        Estimate S μ ι m (fun s => S.embed m (q s) - U s) T b c d (δ m) A R w) := by
    by_cases h : ok m
    · obtain ⟨q,A,R,w,hq,rest⟩ := construct S μ h.1 pos cont hb hc hd h.2.1 h.2.2
      exact ⟨q,A,R,w,hq,fun _ => rest⟩
    exact ⟨fun _ => seed m,0,0,0,rfl,fun h' => (h h').elim⟩
  choose Z A R w h₀ path using run
  refine ⟨Z,A,R,w,h₀,?_,good.mono (fun m h => (path m h).2)⟩
  filter_upwards [good] with m hm
  have traj := (path m hm).1
  exact ⟨traj,fun s hs => hm.2.2.diff _ (traj s hs.le).1⟩

theorem family {seed : ∀ m, X m} {U : ℝ → H} {T ρ b c d : ℝ} {δ : ℕ → ℝ}
    (pos : 0 < T) (rad : 0 < ρ) (cont : ContinuousOn U (Icc (-T) T))
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (lim : Tendsto δ atTop (𝓝 0))
    (data : ∀ᶠ m : ℕ in atTop, Local S μ ι m (seed m) U T ρ b c d (δ m)) :
    ∃ (Z : ∀ m, ℝ → X m) (A R : ℕ → ℝ → SpatialEnergy.Op H) (W' : ℕ → ℝ → H),
      (∀ m, Z m 0 = seed m) ∧
      (∀ᶠ m : ℕ in atTop, Trajectory (S.C m) (S.K m) (restricted S m) (Z m) T ∧
        ∀ s, |s| < T → DifferentiableAt ℝ (energy L) (S.filter m (S.embed m (Z m s)))) ∧
      (∀ᶠ m : ℕ in atTop, Estimate S μ ι m (fun s => S.embed m (Z m s) - U s)
        T b c d (δ m) (A m) (R m) (W' m)) := by
  let k := Real.sqrt (2 * Real.exp ((SpatialEnergy.exponent ι b c d + 1)*T))
  have small : Tendsto (fun m => δ m * k) atTop (𝓝 0) := by simpa using lim.mul_const k
  exact familyWithRadii S μ (ρ := fun _ => ρ) pos cont hb hc hd
    (small.eventually (gt_mem_nhds rad)) data

end Gravity.Continuation
