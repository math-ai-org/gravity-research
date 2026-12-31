module
public import Gravity.Realization
public import Gravity.ScalarLocalization
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-! Real Fourier coefficients on the cubic torus. For each nonzero pair
{k,-k}, the slots span the cosine and sine modes. The zero mode has one slot.
Weights are absorbed into the coordinates of the two Hilbert spaces. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusModes
open Filter Set LegendreFlow SpinRows
open scoped RealInnerProductSpace Topology Real ContDiff

abbrev Label := (Fin 3 → ℤ) × Fin 11
abbrev H := lp (fun _ : Label => ℝ) 2
abbrev Phase := WithLp 2 (H × H)

def wave (j : Label) : ScalarLocalization.Patch := WithLp.toLp 2 fun i => (j.1 i : ℝ)
def frequency (j : Label) := 2 * π * (1/48 : ℝ) * ‖wave j‖
def weight (j : Label) := Real.sqrt (1 + frequency j ^ 2)
def factor (s : ℕ) (j : Label) := weight j ^ s

theorem oneWeight (j : Label) : 1 ≤ weight j :=
  Real.le_sqrt_of_sq_le (by simpa using sq_nonneg (frequency j))

theorem oneFactor (s : ℕ) (j : Label) : 1 ≤ factor s j :=
  one_le_pow₀ (oneWeight j)

theorem pos (s : ℕ) (j : Label) : 0 < factor s j := zero_lt_one.trans_le (oneFactor s j)

def low (m : ℕ) := {j : Label | ‖wave j‖ < 2*m}

theorem finite (m : ℕ) : (low m).Finite := by
  apply ((Set.Finite.pi' (fun _ : Fin 3 => finite_Icc (-(2*(m:ℤ))) (2*(m:ℤ)))).prod
    (finite_univ (α := Fin 11))).subset
  intro j hj
  have bound (i : Fin 3) : |j.1 i| ≤ 2*(m:ℤ) := by
    have h := (PiLp.norm_apply_le (wave j) i).trans (le_of_lt hj)
    change ‖(j.1 i : ℝ)‖ ≤ 2 * (m:ℝ) at h
    rw [Real.norm_eq_abs] at h
    exact_mod_cast h
  exact ⟨fun i => abs_le.mp (bound i), mem_univ _⟩

instance modesFinite (m : ℕ) : Fintype (low m) := (finite m).fintype

abbrev Modes (m : ℕ) := Row (low m)
abbrev Sites (m : ℕ) := Option (low m)

def multiplier (c : Label → ℝ) (hc : ∀ j, |c j| ≤ 1) : H →L[ℝ] H :=
  let f (x : H) : H :=
    ⟨fun j => c j * x j,(lp.memℓp x).norm.mono fun j => by
      rw [norm_mul,Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (hc j)⟩
  let A : H →ₗ[ℝ] H := {
    toFun := f
    map_add' := by
      intro x y
      refine lp.ext (funext fun j => ?_)
      exact mul_add (c j) (x j) (y j)
    map_smul' := by
      intro r x
      refine lp.ext (funext fun j => ?_)
      exact mul_left_comm (c j) r (x j) }
  A.mkContinuous 1 (fun x => by
    rw [one_mul]
    refine lp.norm_mono (by norm_num) (fun j => ?_)
    change ‖c j * x j‖ ≤ ‖x j‖
    rw [norm_mul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hc j))

theorem applyMul (c : Label → ℝ) (hc : ∀ j, |c j| ≤ 1) (x : H) (j : Label) :
    multiplier c hc x j = c j * x j := rfl

theorem contract {c : Label → ℝ} {hc : ∀ j, |c j| ≤ 1} (x : H) :
    ‖multiplier c hc x‖ ≤ ‖x‖ := by
  refine lp.norm_mono (by norm_num) (fun j => ?_)
  rw [applyMul,norm_mul,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (hc j)

def lower (s : ℕ) := multiplier (fun j => (factor s j)⁻¹) (fun j => by
  rw [abs_of_pos (inv_pos.mpr (pos s j))]
  exact inv_le_one_of_one_le₀ (oneFactor s j))

def pair (s : ℕ) : H →L[ℝ] H →L[ℝ] ℝ := (innerSL ℝ).comp (lower (2*s))

theorem separates (s : ℕ) (x y : H) (h : ∀ p, pair s p x = pair s p y) : x = y := by
  refine lp.ext (funext fun j => ?_)
  have e : lower (2*s) (lp.single 2 j 1) =
      lp.single (E := fun _ : Label => ℝ) 2 j (factor (2*s) j)⁻¹ := by
    refine lp.ext (funext fun i => ?_)
    by_cases hi : i = j
    · subst i; simp [lower,applyMul]
    · simp only [lower,applyMul,lp.single_apply_ne _ _ _ hi,mul_zero]
  have k := h (lp.single 2 j 1)
  simp only [pair,ContinuousLinearMap.comp_apply,e,innerSL_apply_apply,lp.inner_single_left,
    Real.inner_apply] at k
  exact mul_left_cancel₀ (inv_ne_zero (pos (2*s) j).ne') k

def model (s : ℕ) (v : Phase → H) (l : H × H → ℝ) : Model Phase H H H where
  position := WithLp.fstL 2 ℝ H H
  momentum := WithLp.sndL 2 ℝ H H
  onto x p := ⟨WithLp.toLp 2 (x,p),rfl,rfl⟩
  incl := lower 1
  pair := pair s
  separate := separates s
  velocity := v
  lagrangian := l

def symplectic (s : ℕ) : Phase →L[ℝ] Phase →L[ℝ] ℝ :=
  let B := (pair s).bilinearComp (WithLp.sndL 2 ℝ H H) ((lower 1).comp (WithLp.fstL 2 ℝ H H))
  B.flip - B

theorem identity (s : ℕ) (v : Phase → H) (l : H × H → ℝ) (x y : Phase) :
    symplectic s x y = omega (model s v l) x y := rfl


/-- A smooth even cutoff with unit pass band and support in radius two. -/
def bump : ContDiffBump (0 : ScalarLocalization.Patch) := ⟨1,2,by norm_num,by norm_num⟩

def symbol (m : ℕ) (j : Label) :=
  if m = 0 then 0 else bump ((m:ℝ)⁻¹ • wave j)

theorem range (m : ℕ) (j : Label) : symbol m j ∈ Icc (0:ℝ) 1 := by
  unfold symbol
  split
  · exact ⟨le_rfl,zero_le_one⟩
  exact ⟨bump.nonneg,bump.le_one⟩

theorem even (m : ℕ) (j : Label) : symbol m (-j.1,j.2) = symbol m j := by
  have e : wave (-j.1,j.2) = -wave j := by
    refine PiLp.ext fun i => ?_
    exact Int.cast_neg _
  simp only [symbol,e,smul_neg,bump.neg]

theorem pass {m : ℕ} (hm : 0 < m) {j : Label} (h : ‖wave j‖ ≤ m) : symbol m j = 1 := by
  rw [symbol,ite_eq_right hm.ne']
  apply bump.one_of_mem_closedBall
  rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity)]
  exact (inv_mul_le_iff₀ (by positivity : (0:ℝ) < m)).mpr (by simpa [bump] using h)

theorem stop {m : ℕ} {j : Label} (h : j ∉ low m) : symbol m j = 0 := by
  unfold symbol
  split
  · rfl
  rename_i ne
  apply bump.zero_of_le_dist
  rw [dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity)]
  exact (le_inv_mul_iff₀ (by positivity : (0:ℝ) < m)).mpr
    (by simpa [bump,mul_comm] using (le_of_not_gt h : 2*(m:ℝ) ≤ ‖wave j‖))

theorem symbolBound (m : ℕ) (j : Label) : |symbol m j| ≤ 1 := by
  rw [abs_of_nonneg (range m j).1]
  exact (range m j).2

def cut (m : ℕ) := multiplier (symbol m) (symbolBound m)

theorem symmetric (m : ℕ) (x y : H) : ⟪cut m x,y⟫ = ⟪x,cut m y⟫ := by
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  refine tsum_congr fun j => ?_
  rw [cut,applyMul,applyMul,Real.inner_apply,Real.inner_apply]
  ring

theorem converges {c : ℕ → Label → ℝ} (hc : ∀ m j, |c m j| ≤ 1)
    (full : ∀ j, ∀ᶠ m in atTop, c m j = 1) (x : H) :
    Tendsto (fun m => multiplier (c m) (hc m) x) atTop (𝓝 x) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨A,hA⟩ := ((lp.hasSum_single (by norm_num) x).eventually
    (Metric.ball_mem_nhds _ (half_pos hε))).exists
  let y : H := ∑ i ∈ A, lp.single 2 i (x i)
  have small : ‖y - x‖ < ε/2 := by rw [← dist_eq_norm]; exact hA
  filter_upwards [(eventually_all_finite A.finite_toSet).mpr (fun j _ => full j)] with m h
  let B := multiplier (c m) (hc m)
  have fix : B y = y := by
    unfold y
    rw [map_sum]
    refine Finset.sum_congr rfl fun i hi => lp.ext (funext fun j => ?_)
    by_cases e : j = i
    · subst j; simp [B,applyMul,h i hi]
    · simp only [B,applyMul,lp.single_apply_ne _ _ _ e,mul_zero]
  rw [dist_eq_norm]
  refine (norm_sub_le_norm_sub_add_norm_sub _ y _).trans_lt ?_
  have aux : ‖B x - y‖ < ε/2 := by
    rw [← fix,← map_sub]
    exact (contract _).trans_lt (by rwa [norm_sub_rev])
  exact (add_lt_add aux small).trans_eq (add_halves ε)

theorem approx (x : H) : Tendsto (fun m => cut m x) atTop (𝓝 x) := by
  refine converges symbolBound (fun j => ?_) x
  filter_upwards [eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ‖wave j‖)] with m hm bound
  exact pass hm bound


def liftOp (A : H →L[ℝ] H) : Phase →L[ℝ] Phase :=
  let p := WithLp.prodContinuousLinearEquiv 2 ℝ H H
  p.symm.toContinuousLinearMap.comp ((A.prodMap A).comp p.toContinuousLinearMap)

theorem liftContract {A : H →L[ℝ] H} (h : ∀ x, ‖A x‖ ≤ ‖x‖) :
    ‖liftOp A‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => ?_)
  rw [one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (h x.fst) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (h x.snd) 2)

theorem liftApprox {A : ℕ → H →L[ℝ] H} (h : ∀ x, Tendsto (fun m => A m x) atTop (𝓝 x))
    (x : Phase) : Tendsto (fun m => liftOp (A m) x) atTop (𝓝 x) := by
  let p := WithLp.prodContinuousLinearEquiv 2 ℝ H H
  exact (p.symm.continuous.tendsto (p x)).comp ((h x.fst).prodMk_nhds (h x.snd))

def filter (m : ℕ) := liftOp (cut m)

theorem filterSym (m : ℕ) : SpatialEnergy.Sym (filter m) := by
  intro x y
  rw [WithLp.prod_inner_apply,WithLp.prod_inner_apply]
  exact congrArg₂ (· + ·) (symmetric m x.fst y.fst) (symmetric m x.snd y.snd)

theorem filterOp (m : ℕ) : ‖filter m‖ ≤ 1 := liftContract (fun _ => contract _)

theorem filterApprox (x : Phase) : Tendsto (fun m => filter m x) atTop (𝓝 x) :=
  liftApprox approx x

end Gravity.TorusModes
