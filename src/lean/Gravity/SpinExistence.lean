module
public import Gravity.SpinCopy
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-! A unit row has a unique comparison orbit on every compact time interval.
The continuation time is uniform on the unit sphere. -/
noncomputable section
@[expose] public section
namespace Gravity.SpinExistence
open SpinWave SpinFourier SpinRows SpinCopy Set Filter Metric
open scoped ComplexConjugate

variable {ι σ : Type} [Fintype σ] [Fintype ι]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

def rhs (o : ι → Op (Row σ)) (n : ℕ) (f : Test ι) (q : Row σ) :=
  -(Complex.I • rowH o n f q q)

theorem smooth (o : ι → Op (Row σ)) (n : ℕ) (f : Test ι) :
    ContDiff ℝ 1 (rhs o n f) := by
  have x : ContDiff ℝ 1 (fun q => point (coordinates o q)) := by
    apply (contDiff_piLp 2).mpr
    intro a
    exact Complex.reCLM.contDiff.comp (ContDiff.inner ℂ contDiff_id
      ((o a).restrictScalars ℝ).contDiff)
  have df : ContDiff ℝ 1 (fderiv ℝ f) := (f.smooth 2).fderiv_right (by norm_num)
  have g (p : ι) : ContDiff ℝ 1 (fun q => gradient f (coordinates o q) p) :=
    Complex.reCLM.contDiff.comp ((df.comp x).clm_apply contDiff_const)
  have e (q : Row σ) : rowH o n f q q = ∑ p, ((n : ℝ)⁻¹ * gradient f (coordinates o q) p) •
      (o p) q := evalSum _ _
  unfold rhs
  simp_rw [e]
  have hc (p : ι) : ContDiff ℝ 1 (fun q => (o p) q) := ((o p).restrictScalars ℝ).contDiff
  fun_prop

def ExistsOn (F : V → V) (x : V) (d : ℝ) :=
  ∃ q : ℝ → V, q 0 = x ∧ ∀ t, |t| ≤ d → HasDerivAt q (F (q t)) t

theorem localTime [CompleteSpace V] {F : V → V} {s : Set V}
    (hf : ∀ x ∈ s, ContDiffAt ℝ 1 F x) (hs : IsCompact s) :
    ∃ d : ℝ, 0 < d ∧ ∀ x ∈ s, ExistsOn F x d := by
  apply hs.induction_on (p := fun u => ∃ d : ℝ, 0 < d ∧ ∀ x ∈ u, ExistsOn F x d)
  · exact ⟨1, one_pos, fun _ h => h.elim⟩
  · rintro a b hab ⟨d, hd, h⟩
    exact ⟨d, hd, fun x hx => h x (hab hx)⟩
  · rintro a b ⟨d, hd, h⟩ ⟨e, he, k⟩
    refine ⟨min d e, lt_min hd he, fun x hx => ?_⟩
    rcases hx with hx | hx
    · obtain ⟨q, hq, eq⟩ := h x hx
      exact ⟨q, hq, fun t ht => eq t (le_min_iff.mp ht).1⟩
    · obtain ⟨q, hq, eq⟩ := k x hx
      exact ⟨q, hq, fun t ht => eq t (le_min_iff.mp ht).2⟩
  · intro x hx
    obtain ⟨r, hr, ε, hε, k⟩ :=
      (hf x hx).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt 0
    refine ⟨closedBall x r, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ hr),
      ε/2, half_pos hε, fun y hy => ?_⟩
    obtain ⟨q, hq, eq⟩ := k y hy
    refine ⟨q, hq, fun t ht => eq t ?_⟩
    obtain ⟨_, _⟩ := abs_le.mp ht
    constructor <;> linarith

def join (q r : ℝ → V) (a t : ℝ) := if t ≤ a then q t else r t

theorem glue {F : V → V} {q r : ℝ → V} {a b c : ℝ}
    (h : q b = r b)
    (left : ∀ t ∈ Icc a b, HasDerivAt q (F (q t)) t)
    (right : ∀ t ∈ Icc b c, HasDerivAt r (F (r t)) t)
    (t : ℝ) (ht : t ∈ Icc a c) :
    HasDerivAt (join q r b) (F (join q r b t)) t := by
  rcases lt_trichotomy t b with lt | eq | gt
  · rw [show join q r b t = q t from ite_eq_left lt.le]
    apply (left t ⟨ht.1, lt.le⟩).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds lt] with u hu
    exact ite_eq_left (le_of_lt hu)
  · subst t
    have l : HasDerivWithinAt (join q r b) (F (q b)) (Iic b) b :=
      (left b ⟨ht.1, le_rfl⟩).hasDerivWithinAt.congr_of_mem
        (fun _ hu => ite_eq_left hu) le_rfl
    have k : HasDerivWithinAt (join q r b) (F (r b)) (Ici b) b := by
      apply (right b ⟨le_rfl, ht.2⟩).hasDerivWithinAt.congr_of_mem _ le_rfl
      intro u hu
      rcases eq_or_lt_of_le hu with e | lt
      · subst u; simp [join, h]
      · exact ite_eq_right (not_le.mpr lt)
    rw [← h] at k
    have lk := l.union k
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at lk
    rw [show join q r b b = q b from ite_eq_left le_rfl]
    exact lk
  · rw [show join q r b t = r t from ite_eq_right (not_le.mpr gt)]
    apply (right t ⟨gt.le, ht.2⟩).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds gt] with u hu
    exact ite_eq_right (not_le.mpr hu)

theorem translate {F : V → V} {x : V} {d : ℝ} (h : ExistsOn F x d) (a : ℝ) :
    ∃ q : ℝ → V, q a = x ∧ ∀ t ∈ Icc (a-d) (a+d), HasDerivAt q (F (q t)) t := by
  obtain ⟨r, hr, eq⟩ := h
  refine ⟨fun t => r (t-a), by simpa, fun t ht => ?_⟩
  have e := eq (t-a) (abs_le.mpr (by constructor <;> linarith [ht.1, ht.2]))
  simpa [Function.comp_def] using e.scomp t ((hasDerivAt_id' t).sub_const a)

theorem extend {F : V → V} {x : V} {good : V → Prop} {d T : ℝ} (hd : 0 < d) (hT : 0 ≤ T)
    (step : ∀ v, good v → ExistsOn F v d)
    (q : ℝ → V) (init : q 0 = x)
    (eq : ∀ t, |t| ≤ T → HasDerivAt q (F (q t)) t)
    (unit : ∀ t, |t| ≤ T → good (q t)) :
    ExistsOn F x (T+d) := by
  obtain ⟨u, hu, du⟩ := translate (step (q (-T)) (unit _ (by simp [abs_of_nonneg hT]))) (-T)
  obtain ⟨v, hv, dv⟩ := translate (step (q T) (unit _ (by simp [abs_of_nonneg hT]))) T
  let r := join u q (-T)
  have e (t : ℝ) (ht : t ∈ Icc (-T) T) : r t = q t := by
    unfold r join
    split
    · rename_i h; rw [le_antisymm h ht.1, hu]
    · rfl
  have dr := glue (a := -T-d) (c := T) hu
    (fun s hs => du s ⟨hs.1, by linarith [hs.2]⟩) (fun s hs => eq s (abs_le.mpr hs))
  have endpt : r T = v T := (e T ⟨by linarith, le_rfl⟩).trans hv.symm
  refine ⟨join r v T, ?_, fun s hs => ?_⟩
  · rw [join, ite_eq_left hT, e 0 ⟨neg_nonpos.mpr hT, hT⟩, init]
  exact glue endpt dr (c := T+d) (fun t ht => dv t ⟨by linarith [ht.1], ht.2⟩)
    s ⟨by linarith [(abs_le.mp hs).1], (abs_le.mp hs).2⟩

theorem existsRow {o : ι → Op (Row σ)} (ho : ∀ a, IsSelfAdjoint (o a))
    (n : ℕ) (f : Test ι) {x : Row σ} (hx : ‖x‖ = 1) (T : Slab) :
    ∃ q, q 0 = x ∧ RowEquation o n f q T := by
  obtain ⟨d, hd, h⟩ := localTime (fun _ _ => (smooth o n f).contDiffAt) (isCompact_sphere 0 1)
  have step (v : Row σ) (hv : ‖v‖ = 1) : ExistsOn (rhs o n f) v d :=
    h v (by simpa [mem_sphere])
  have iter (k : ℕ) : ExistsOn (rhs o n f) x (k*d) := by
    induction k with
    | zero =>
      obtain ⟨q, init, eq⟩ := step x hx
      exact ⟨q, init, fun s hs => eq s (hs.trans (by simpa using hd.le))⟩
    | succ k ih =>
      obtain ⟨q, init, eq⟩ := ih
      rw [Nat.cast_succ, add_mul, one_mul]
      exact extend (good := fun v => ‖v‖ = 1) hd (by positivity) step q init eq
        (fun t ht => normRow ho (n := n) (f := f)
          (T := ⟨-(k*d),k*d,neg_nonpos.mpr (by positivity),by positivity⟩)
          (fun t a => eq t (abs_le.mpr a)) (by rw [init, hx]) t (abs_le.mp ht))
  obtain ⟨k, hk⟩ := exists_nat_gt (T.radius/d)
  obtain ⟨q, init, eq⟩ := iter k
  exact ⟨q, init, fun t ht => eq t ((Slab.bound ht).trans ((div_lt_iff₀ hd).mp hk).le)⟩

theorem unique {o : ι → Op (Row σ)} (ho : ∀ a, IsSelfAdjoint (o a))
    {n : ℕ} {f : Test ι} {q r : ℝ → Row σ} {T : Slab}
    (hq : RowEquation o n f q T) (hr : RowEquation o n f r T)
    (unit : ‖q 0‖ = 1) (eq : q 0 = r 0) (t : ℝ) (ht : t ∈ T.closed) :
    q t = r t := by
  obtain ⟨K, hK⟩ := (smooth o n f).contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0 : Row σ) 1) (isCompact_closedBall _ _)
  have h := SpinDynamics.both (F := q - r)
    (G := fun s => rhs o n f (q s) - rhs o n f (r s)) K.coe_nonneg
    (fun s hs => (hq s hs).sub (hr s hs)) (fun s hs => by
      have u : q s ∈ closedBall (0 : Row σ) 1 := by
        simp [mem_closedBall, normRow ho hq unit s hs]
      have v : r s ∈ closedBall (0 : Row σ) 1 := by
        simp [mem_closedBall, normRow ho hr (eq ▸ unit) s hs]
      simpa only [dist_eq_norm, Pi.sub_apply] using hK.dist_le_mul _ u _ v) t ht
  simpa [eq, sub_eq_zero] using h

theorem constants {o : ι → Op (Row σ)} (ho : ∀ a, IsSelfAdjoint (o a))
    (span : ∀ A : Op (Row σ), IsSelfAdjoint A → A ∈ Submodule.span ℝ (range o)) :
    ∃ c, LieLaw o 1 c := by
  have h (p a : ι) : IsSelfAdjoint ((Complex.I • o p)*o a - o a*(Complex.I • o p)) := by
    unfold IsSelfAdjoint
    rw [star_sub, star_mul, star_mul, star_smul, Complex.star_def, Complex.conj_I,
      show star (o a) = o a from ho a, show star (o p) = o p from ho p, neg_smul,
      mul_neg, neg_mul, neg_sub_neg]
  choose c hc using fun p a => (Submodule.mem_span_range_iff_exists_fun ℝ).mp (span _ (h p a))
  exact ⟨c, fun p a => (one_smul ℝ _).trans (hc p a).symm⟩

/-- Fixed-resolution copy theorem. Only the real symbol, the spanning
Hermitian family, the row count and the unit input row enter. -/
theorem realization [Nonempty σ] {o : ι → Op (Row σ)} (ho : ∀ a, IsSelfAdjoint (o a))
    (span : ∀ A : Op (Row σ), IsSelfAdjoint A → A ∈ Submodule.span ℝ (range o))
    {n : ℕ} (hn : 0 < n) {f : Test ι} (hf : ∀ y, conj (f y) = f y)
    {x : Row σ} (hx : ‖x‖ = 1) (T : Slab) :
    ∃ q, q 0 = x ∧ RowEquation o n f q T ∧
      (∀ r, r 0 = x → RowEquation o n f r T → ∀ t, t ∈ T.closed → r t = q t) ∧
      ∀ g : Test ι, ∀ ε : ℝ, 0 < ε →
        ∀ᶠ J : ℕ in atTop, ∀ t : ℝ, t ∈ T.closed → error o n J f g q t < ε := by
  obtain ⟨c, law⟩ := constants ho span
  obtain ⟨q, init, eq⟩ := existsRow ho n f hx T
  refine ⟨q, init, eq, fun r hr he => unique ho he eq (by rw [hr, hx]) (hr.trans init.symm),
    fun g ε hε => ?_⟩
  exact uniformLimit ho law hn hf g eq (by rw [init, hx]) hε

end Gravity.SpinExistence
