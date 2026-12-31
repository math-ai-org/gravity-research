module
public import Gravity.SpinMoments
public import Gravity.SpinDecode

/-! A copy count chosen from a finite device and output weights, before
the trajectory or the observation time. Frequencies are in radians. -/
noncomputable section
@[expose] public section
namespace Gravity.SpinJoint
open SpinWave SpinFourier SpinRows SpinCopy SpinChart SpinRealization SpinContinuum SpinMoments
open scoped ContDiff Topology ComplexInnerProductSpace

variable {σ V : Type} [Fintype σ] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {n : ℕ} {C : Chart V σ n} {K : Set V} {H : V → ℝ} (D : Device C K H)

def constants := Classical.choose (SpinExistence.constants D.ho D.span)
def size := 1 + ∑ a, ‖D.o a‖
def exponent := rate D.f (scaled n (constants D)) (size D)

theorem rateFormula : exponent D = (n:ℝ)⁻¹ *
    (∑ a, ∑ b, ∑ p, |constants D p a b|) *
    (mass D.f 1 + 2 * size D * mass D.f 2) := by
  simp only [exponent, rate, coefficient, scaled, abs_mul, abs_inv, Nat.abs_cast, Finset.mul_sum]

theorem sizePos : 0 < size D := by unfold size; positivity
theorem expNonneg : 0 ≤ exponent D := rateNonneg _ _ (sizePos D).le

variable {ι : Type} [Fintype ι] (L : ι → V →L[ℝ] ℝ) (w : ι → ℝ)

def amplitude := 1 + ∑ i, |w i| * mass (D.test (L i)) 1

def threshold := (n:ℝ)^2 * amplitude D L w ^ 2 * size D ^ 2 *
  Real.exp (2*n*exponent D)

theorem ampPos : 0 < amplitude D L w := by
  have h := Finset.sum_nonneg (s := Finset.univ)
    (fun i _ => mul_nonneg (abs_nonneg (w i)) (massNonneg (D.test (L i)) 1))
  exact add_pos_of_pos_of_nonneg zero_lt_one h

theorem copies (hn : 0 < n) {J : ℕ} (large : threshold D L w ≤ (J:ℝ)) :
    0 < J ∧ amplitude D L w * (size D / Real.sqrt J * Real.exp (exponent D*n)) ≤
      (n:ℝ)⁻¹ := by
  have ha := ampPos D L w
  have hs := sizePos D
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have sq : ((n:ℝ)*amplitude D L w*size D*Real.exp (exponent D*n))^2 ≤ (J:ℝ) := by
    rw [mul_pow,mul_pow,mul_pow, ← Real.exp_natCast_mul]
    push_cast
    rw [show 2 * (exponent D * n) = 2 * n * exponent D by ring]
    exact large
  have hj : 0 < (J:ℝ) := lt_of_lt_of_le (by positivity) sq
  have le := Real.le_sqrt_of_sq_le sq
  refine ⟨by exact_mod_cast hj, ?_⟩
  field_simp
  linarith only [le]

def errorSum (J : ℕ) (Z : ℝ → V) (t : ℝ) :=
  ∑ i, |w i| * discrepancy D J Z (L i) (L i (Z t)) t

def errorNorm (J : ℕ) (Z : ℝ → V) (t : ℝ) :=
  Real.sqrt (∑ i, (w i * discrepancy D J Z (L i) (L i (Z t)) t)^2)

theorem sumBound (J : ℕ) (Z : ℝ → V) (t : ℝ) :
    errorNorm D L w J Z t ≤ errorSum D L w J Z t := by
  unfold errorNorm errorSum
  have nn (i : ι) : 0 ≤ discrepancy D J Z (L i) (L i (Z t)) t := norm_nonneg _
  have h := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
    (fun i _ => mul_nonneg (abs_nonneg (w i)) (nn i))
  apply Real.sqrt_le_iff.mpr
  exact ⟨Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (nn i),
    by simpa only [mul_pow,sq_abs] using h⟩

variable [Nonempty σ]

theorem bound (hn : 0 < n)
    (regular : ∀ x ∈ K, ‖encode C x‖ < 1) (smooth : SmoothNear K H)
    {T : Slab} {Z : ℝ → V} (path : Trajectory C K H Z T)
    {J : ℕ} (hj : 0 < J) (A : V →L[ℝ] ℝ) {t : ℝ} (ht : t ∈ T.closed) (time : |t| ≤ (n:ℝ)) :
    discrepancy D J Z A (A (Z t)) t ≤
      mass (D.test A) 1 * (size D / Real.sqrt J * Real.exp (exponent D*n)) := by
  let q := fun s => row C (Z s)
  let c := constants D
  have law : LieLaw D.o 1 c := Classical.choose_spec (SpinExistence.constants D.ho D.span)
  have op (i : Fin D.m) : ‖D.o i‖ ≤ size D := by
    exact le_trans (Finset.single_le_sum (fun j _ => norm_nonneg (D.o j)) (Finset.mem_univ i))
      (le_add_of_nonneg_left zero_le_one)
  have unit (s : ℝ) (hs : s ∈ (Slab.segment t).closed) : ‖q s‖ = 1 :=
    chartUnit C (regular _ (path s (Slab.toPoint ht hs)).1)
  have ode (s : ℝ) (hs : s ∈ (Slab.segment t).closed) (a : Fin D.m) :
      HasDerivAt (fun u => coordinates D.o (q u) a)
        (field D.f (scaled n c) (coordinates D.o (q s)) a) s := by
    obtain ⟨mem,v,dz,ham⟩ := path s (Slab.toPoint ht hs)
    exact canonical C D.ho law dz (regular _ mem)
      ((smooth _ mem).self_of_nhds.differentiableAt (by simp)) ham (D.rep _ mem) a
  have h := SpinMoments.comparison (SpinRows.hermitian D.ho _) (averageLaw law hn hj)
    D.f D.hf (power (q 0) (n*J)) (sizePos D).le
    (fun i => (uniform _ (Nat.mul_pos hn hj) i).trans (op i))
    (fun s => coordinates D.o (q s))
    (fun s hs i => (expectBound (unit s hs) _).trans (op i)) ode t (Slab.finish t)
  rw [Slab.segmentRadius] at h
  have init := product (Nat.mul_pos hn hj) D.ho (unit 0 (Slab.segment t).zero)
  have e := SpinMoments.read (SpinRows.hermitian D.ho (n*J)) (D.test A)
    (coordinates D.o (q t)) (state D.o n J D.f (q 0) t)
  have eq := value C (D.realTest A) (D.out A _ (path t ht).1)
  change D.test A (point (coordinates D.o (q t))) = ↑(A (Z t)) at eq
  rw [eq, Complex.coe_smul] at e
  refine e.trans (mul_le_mul_of_nonneg_left (h.trans ?_) (massNonneg _ _))
  refine mul_le_mul (init.trans ?_) (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left time (expNonneg D))) (Real.exp_pos _).le
    (div_nonneg (sizePos D).le (Real.sqrt_nonneg _))
  exact div_le_div₀ (sizePos D).le (le_add_of_nonneg_left zero_le_one) (by positivity)
    (Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_mul_of_pos_left J hn))

theorem weighted (hn : 0 < n)
    (regular : ∀ x ∈ K, ‖encode C x‖ < 1) (smooth : SmoothNear K H)
    {J : ℕ} (large : threshold D L w ≤ (J:ℝ))
    {T : Slab} {Z : ℝ → V} (path : Trajectory C K H Z T) {t : ℝ}
    (ht : t ∈ T.closed) (time : |t| ≤ (n:ℝ)) :
    errorSum D L w J Z t ≤ (n:ℝ)⁻¹ := by
  obtain ⟨hj,h⟩ := copies D L w hn large
  apply le_trans _ h
  rw [amplitude,add_mul,one_mul,Finset.sum_mul]
  apply le_add_of_nonneg_of_le
  · exact mul_nonneg (div_nonneg (sizePos D).le (Real.sqrt_nonneg _)) (Real.exp_pos _).le
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (bound D hn regular smooth path hj _ ht time) (abs_nonneg _)


/-- The coordinate weights in §3.4 with angular wave numbers k. -/
def sobolev (n : ℕ) (k : ι → ℝ) (i : ι) := Real.sqrt ((1 + (k i)^2)^(n+1))

theorem modes (hn : 0 < n) (k : ι → ℝ)
    (regular : ∀ x ∈ K, ‖encode C x‖ < 1) (smooth : SmoothNear K H)
    {J : ℕ} (large : threshold D L (sobolev n k) ≤ (J:ℝ))
    {T : Slab} {Z : ℝ → V} (path : Trajectory C K H Z T) {t : ℝ}
    (ht : t ∈ T.closed) (time : |t| ≤ (n:ℝ)) {s : ℕ} (hs : s ≤ n+1) :
    Real.sqrt (∑ i, (1+(k i)^2)^s * (discrepancy D J Z (L i) (L i (Z t)) t)^2) ≤
      (n:ℝ)⁻¹ := by
  refine le_trans ?_ ((sumBound D L (sobolev n k) J Z t).trans
    (weighted D L _ hn regular smooth large path ht time))
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_pow,sobolev,Real.sq_sqrt (by positivity)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀
    (le_add_of_nonneg_right (sq_nonneg _)) hs) (sq_nonneg _)


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [Nonempty σ] in
def budget (I : V →L[ℝ] E) : ℕ :=
  let _ := SpinDecode.finite C
  let b := Module.finBasis ℝ V
  ⌈threshold D (fun i => (b.coord i).toContinuousLinearMap) (fun i => ‖I (b i)‖)⌉₊

theorem reconstruct (hn : 0 < n)
    (regular : ∀ x ∈ K, ‖encode C x‖ < 1) (smooth : SmoothNear K H)
    (I : V →L[ℝ] E) {J : ℕ} (large : budget D I ≤ J)
    {T : Slab} {Z : ℝ → V} (path : Trajectory C K H Z T) {t : ℝ}
    (ht : t ∈ T.closed) (time : |t| ≤ (n:ℝ)) :
    ‖I (SpinDecode.decode D J (Z 0) t) - I (Z t)‖ ≤ (n:ℝ)⁻¹ := by
  let _ := SpinDecode.finite C
  let b := Module.finBasis ℝ V
  let A := fun i => (b.coord i).toContinuousLinearMap
  let W := fun i => ‖I (b i)‖
  have high : threshold D A W ≤ (J:ℝ) := Nat.ceil_le.mp large
  have expand : ∑ i, A i (Z t) • b i = Z t := b.sum_repr _
  have eq : I (SpinDecode.decode D J (Z 0) t) - I (Z t) =
      ∑ i, (SpinDecode.read D J (Z 0) t (A i) - A i (Z t)) • I (b i) := by
    simp_rw [sub_smul, Finset.sum_sub_distrib, ← map_smul, ← map_sum, expand]
    rfl
  rw [eq]
  refine (norm_sum_le _ _).trans (le_trans ?_ (weighted D A W hn regular smooth high path ht time))
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_smul, Real.norm_eq_abs, mul_comm, abs_of_nonneg (show 0 ≤ W i from norm_nonneg _)]
  exact mul_le_mul_of_nonneg_left (SpinDecode.readError D regular path J _ ht) (norm_nonneg _)

open Filter
open scoped Topology

theorem diagonal {X τ : ℕ → Type} [∀ m, NormedAddCommGroup (X m)] [∀ m, NormedSpace ℝ (X m)]
    [∀ m, Fintype (τ m)] [∀ m, Nonempty (τ m)]
    {chart : ∀ m, Chart (X m) (τ m) (rows m)} {region : ∀ m, Set (X m)}
    {ham : ∀ m, X m → ℝ}
    (D : ∀ m, Device (chart m) (region m) (ham m))
    (I : ∀ m, X m →L[ℝ] E)
    (regular : ∀ m x, x ∈ region m → ‖encode (chart m) x‖ < 1)
    (smooth : ∀ m, SmoothNear (region m) (ham m))
    {Z : ∀ m, ℝ → X m} {U : ℝ → E} {T : Slab}
    (traj : ∀ᶠ m : ℕ in atTop, Trajectory (chart m) (region m) (ham m) (Z m) T)
    (close : ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, ∀ t, t ∈ T.closed → ‖I m (Z m t) - U t‖ < ε)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ J : ℕ, budget (D m) (I m) ≤ J → ∀ t, t ∈ T.closed →
      ‖I m (SpinDecode.decode (D m) J (Z m 0) t) - U t‖ < ε := by
  have big : Tendsto (fun m => (rows m:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (f := id)
      (fun m => by change m ≤ rows m; unfold rows; omega) tendsto_id)
  filter_upwards [traj, close _ (half_pos hε), big.eventually (eventually_ge_atTop T.radius),
      big.inv_tendsto_atTop.eventually (gt_mem_nhds (half_pos hε))] with m tr near tm sm
  intro J large t ht
  refine (norm_sub_le_norm_sub_add_norm_sub _ (I m (Z m t)) _).trans_lt ?_
  have e := reconstruct (D m) (by unfold rows; omega) (regular m) (smooth m) (I m)
    large tr ht ((Slab.bound ht).trans tm)
  exact (add_lt_add (e.trans_lt sm) (near t ht)).trans_eq (add_halves ε)

end Gravity.SpinJoint
