module
public import Gravity.ClockNull

/-! Recover the target second moments from the vanishing relation and
the exact commutator. No bound on the observables is assumed. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockBoson
open ClockTruncation ClockFock ClockPackets Module Filter Topology Complex
open scoped ComplexInnerProductSpace ComplexConjugate

variable {σ : Type} [Fintype σ] [DecidableEq σ]
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {α : Type} [Fintype α] [DecidableEq α]
  {D J : Matrix α α ℂ} {A : Matrix α σ ℂ}

def residual (D J : Matrix α α ℂ) (A : Matrix α σ ℂ) (v : Vec σ) (i : α) :=
  act (1 + I • (D*J)) (fun j => field A j v) i

omit [Fintype α] [DecidableEq α] in
theorem realEntry {B : Matrix α α ℂ} (h : Bᴴ = Bᵀ) (i j : α) :
    (B i j).im = 0 := by
  have eq : conj (B i j) = B i j := congrFun (congrFun h j) i
  exact Complex.conj_eq_iff_im.mp eq

theorem polar (hD : Dᴴ = Dᵀ) (hJ : Jᴴ = Jᵀ) (A : Matrix α σ ℂ) (w v : Vec σ) (j : α) :
    (⟪w,residual D J A v j⟫).re = (⟪w,field A j v⟫).re -
      ∑ a, ((D*J) j a).re * (⟪w,field A a v⟫).im := by
  have r : (D*J)ᴴ = (D*J)ᵀ := by rw [conjTranspose_mul, transpose_mul, hD, hJ]
  have e : residual D J A v j =
      field A j v + ∑ a, (I * (D*J) j a) • field A a v := by
    simp [residual, act, Matrix.one_apply, add_smul, ite_smul, Finset.sum_add_distrib]
  rw [e, inner_add_right, inner_sum, add_re, re_sum]
  simp only [ket, mul_re, mul_im, I_re, I_im, realEntry r, zero_mul, one_mul, neg_zero, zero_add, Finset.sum_neg_distrib, sub_eq_add_neg]

theorem covarianceError (hp : D.PosSemidef) (hs : Dᵀ = D) (hj : Jᴴ = -J)
    (tr : Jᵀ = -J) (jj : J*J = -1) (h : A * Aᴴ = 1 - I • J)
    (i j : α) {v : Vec σ} (hv : ‖v‖ = 1) :
    |(⟪field A i v,field A j v⟫).re - (D i j).re| ≤ ‖field A i v‖ * ‖residual D J A v j‖ := by
  have r : Dᴴ = Dᵀ := hp.isHermitian.eq.trans hs.symm
  have s : Jᴴ = Jᵀ := hj.trans tr.symm
  have eq : ∑ a, ((D*J) j a).re * (J i a).re = (D i j).re := by
    have e : (D*J*Jᵀ) j i = D i j := by
      rw [tr, Matrix.mul_neg, Matrix.mul_assoc, jj, Matrix.mul_neg, Matrix.mul_one, neg_neg]
      exact congrFun (congrFun hs i) j
    rw [← e, Matrix.mul_apply, re_sum]
    simp only [mul_re, transpose_apply, realEntry s, mul_zero, sub_zero]
  have b := (abs_re_le_norm ⟪field A i v,residual D J A v j⟫).trans
    (norm_inner_le_norm _ _)
  rw [polar r s] at b
  simp_rw [fun a => imaginary h tr i a hv, eq] at b
  exact b

theorem meanError (hp : D.PosSemidef) (hs : Dᵀ = D) (hj : Jᴴ = -J)
    (tr : Jᵀ = -J) (A : Matrix α σ ℂ) (i : α) {v : Vec σ} (hv : ‖v‖ = 1) :
    ‖⟪v,field A i v⟫‖ ≤ ‖residual D J A v i‖ := by
  have real (j : α) : conj ⟪v,field A j v⟫ = ⟪v,field A j v⟫ := by rw [inner_conj_symm, self]
  have t := (abs_re_le_norm ⟪v,residual D J A v i⟫).trans (norm_inner_le_norm _ _)
  rw [polar (hp.isHermitian.eq.trans hs.symm) (hj.trans tr.symm), hv, one_mul] at t
  simp only [fun j => conj_eq_iff_im.mp (real j), mul_zero, Finset.sum_const_zero, sub_zero] at t
  have e := congrArg norm (conj_eq_iff_re.mp (real i))
  rw [norm_real, Real.norm_eq_abs] at e
  exact e.symm.le.trans t

omit [Fintype α] [DecidableEq α] in
theorem recover {g : ℕ → α → ℝ} {b : ℕ → α → α → ℝ} {r : ℕ → α → ℝ}
    {a : α → α → ℝ} (diag : ∀ k i, b k i i = g k i ^ 2)
    (pos : ∀ k i, 0 ≤ g k i) (err : ∀ k i j, |b k i j - a i j| ≤ g k i * r k j)
    (small : ∀ i, Tendsto (fun k => r k i) atTop (𝓝 0)) (i j : α) :
    Tendsto (fun k => b k i j) atTop (𝓝 (a i j)) := by
  let B := |a i i| + 2
  have bound : ∀ᶠ k in atTop, g k i ≤ B := by
    filter_upwards [(small i).eventually (gt_mem_nhds zero_lt_one)] with k hk
    have e := (le_abs_self _).trans (err k i i)
    rw [diag] at e
    change r k i < 1 at hk
    unfold B
    by_contra! gt
    have p : 0 < g k i := by linarith [abs_nonneg (a i i)]
    nlinarith [le_abs_self (a i i), mul_lt_mul_of_pos_left hk p]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have t := (small j).abs.const_mul B
  rw [abs_zero, mul_zero] at t
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ t
  filter_upwards [bound] with k hk
  rw [Real.norm_eq_abs]
  have h := err k i j
  have e : |g k i| ≤ B := by rw [abs_of_nonneg (pos k i)]; exact hk
  exact h.trans ((le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right e (abs_nonneg _)))

def centered (v w : Vec σ) := w - ⟪v,w⟫ • v

theorem centeredInner {v : Vec σ} (hv : ‖v‖ = 1) (w u : Vec σ) :
    ⟪centered v w, centered v u⟫ = ⟪w,u⟫ - conj ⟪v,w⟫ * ⟪v,u⟫ := by
  rw [centered, centered, inner_sub_left, inner_sub_right, bra, ket, inner_sub_right, ket,
    inner_self_eq_norm_sq_to_K, hv, inner_conj_symm]
  simp only [RCLike.ofReal_one, one_pow]
  ring

/-- Each vector is finite and normalized. Both the vacuum relation
and the exact variance are derived, with the factor two kept in D. -/
theorem covarianceLimit (hp : D.PosSemidef) (hs : Dᵀ = D) (p : D*J*D = J)
    (hj : Jᴴ = -J) (tr : Jᵀ = -J) (jj : J*J = -1)
    (ha : Aᴴ * A = (2:ℂ) • (1 : Matrix σ σ ℂ)) (h : A * Aᴴ = 1 - I • J) (i j : α) :
    Tendsto (fun k =>
      let v := squeezed D A k
      (⟪centered v (field A i v), centered v (field A j v)⟫).re)
        atTop (𝓝 (D i j).re) := by
  let v := squeezed D A
  have hv (k : ℕ) : ‖v k‖ = 1 := unit _ _
  have r (b : α) : Tendsto (fun k => ‖residual D J A (v k) b‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using! (vanishing hp hs p tr jj ha h b).norm
  have mean (b : α) : Tendsto (fun k => ⟪v k,field A b (v k)⟫) atTop (𝓝 0) :=
    squeeze_zero_norm (fun k => meanError hp hs hj tr A b (hv k)) (r b)
  have second := recover
    (g := fun k i => ‖field A i (v k)‖)
    (b := fun k i j => (⟪field A i (v k),field A j (v k)⟫).re) (a := fun i j => (D i j).re)
    (fun k i => inner_self_eq_norm_sq (𝕜 := ℂ) _) (fun k i => norm_nonneg _)
    (fun k i j => covarianceError hp hs hj tr jj h i j (hv k)) r i j
  have prod := Complex.continuous_re.continuousAt.tendsto.comp
    (((continuous_star.continuousAt.tendsto.comp (mean i))).mul (mean j))
  have res := second.sub prod
  rw [mul_zero, zero_re, sub_zero] at res
  exact res.congr' (Eventually.of_forall fun k => by
    change _ = (⟪centered (v k) (field A i (v k)),centered (v k) (field A j (v k))⟫).re
    rw [centeredInner (hv k), sub_re]
    rfl)

end Gravity.ClockBoson
