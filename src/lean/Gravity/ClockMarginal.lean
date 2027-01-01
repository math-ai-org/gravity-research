module
public import Gravity.ClockProjection

/-! From concentration of the empirical spins to purity of the mean
copy. It suffices that the reference projector belongs to their span. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockReadout
open SpinWave SpinFourier SpinRows Set Filter Topology ClockSymbol
open scoped ComplexInnerProductSpace ComplexConjugate

variable {σ ι : Type} [Fintype σ] {N : ℕ}

def block (A : Op (Row σ)) (n : ℕ) := average (fun _ : Unit => A) n ()

theorem blockExpect (A : Op (Row σ)) (q : Many σ N) :
    expect (block A N) q = (N:ℝ)⁻¹ * ∑ i, expect (site i A) q := by
  change (⟪q,(N:ℝ)⁻¹ • (∑ i : Fin N, site i A) q⟫).re = _
  rw [SpinWave.evalSum,← Complex.coe_smul,inner_smul_right,inner_sum]
  simp [expect]

theorem tensorExpect (A : Op (Row σ)) {q : Fin N → Row σ} (unit : ∀ j, ‖q j‖ = 1)
    (i : Fin N) : expect (site i A) (tensor q) = expect A (q i) := by
  unfold expect
  rw [siteTensor,factor,Finset.prod_eq_single i,Function.update_self]
  · intro j _ h
    rw [Function.update_of_ne h,inner_self_eq_norm_sq_to_K,unit]
    simp
  simp

theorem powerExpect (A : Op (Row σ)) {v : Row σ} (hv : ‖v‖ = 1) (pos : 0 < N) :
    expect (block A N) (power v N) = expect A v := by
  rw [blockExpect,power]
  simp [tensorExpect A (fun _ => hv), (show (N:ℝ) ≠ 0 by positivity)]

theorem blockLinear [Fintype ι] (o : ι → Op (Row σ)) (r : ι → ℝ) (n : ℕ) :
    block (∑ i, r i • o i) n = ∑ i, r i • average o n i := by
  have h (j : Fin n) : site j (∑ i, r i • o i) = ∑ i, r i • site j (o i) := by
    let L := (liftSite (σ := σ) j).restrictScalars ℝ
    change L _ = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul L (r i) (o i)
  unfold block average
  simp only [h]
  rw [Finset.sum_comm,Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [smul_comm,← Finset.smul_sum]

theorem observed [Fintype ι] {τ : ℕ → Type} [∀ J, Fintype (τ J)]
    (O : ∀ J, ι → Op (Row (τ J))) (ψ : ∀ J, Row (τ J)) (unit : ∀ J, ‖ψ J‖ = 1) (x : ι → ℝ)
    (conc : Tendsto (fun J => ‖err (O J) x (ψ J)‖) atTop (𝓝 0)) (i : ι) :
    Tendsto (fun J => expect (O J i) (ψ J)) atTop (𝓝 (x i)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) _ conc
  intro J
  have b := (Complex.abs_re_le_norm (⟪ψ J,err (O J) x (ψ J) i⟫)).trans
    (norm_inner_le_norm _ _)
  rw [unit,one_mul] at b
  refine le_trans ?_ (b.trans (norm_le_pi_norm _ _))
  simp [err,inner_sub_right,← Complex.coe_smul,inner_smul_right,
    inner_self_eq_norm_sq_to_K,unit,expect]

variable [Nonempty σ]

theorem rowLoss {v : Row σ} (hv : ‖v‖ = 1) {q : Many σ N} (hq : ‖q‖ = 1) (n : 0 < N) :
    defect (power v N) q ≤ N * (1 - expect (block (ray v) N) q) := by
  have l (i : Fin N) : ‖q - site i (ray v) q‖^2 = 1 - expect (site i (ray v)) q := by
    let P := site i (ray v)
    have a : IsSelfAdjoint P := siteHermitian _ (rayAdjoint v)
    have id : P*P = P := by unfold P; rw [← siteMul,rayIdem hv]
    have h : ⟪P q,P q⟫ = ⟪q,P q⟫ :=
      (a.isSymmetric q (P q)).trans (congrArg (inner ℂ q) (DFunLike.congr_fun id q))
    rw [← loss a id, hq,one_pow,expect,← h,inner_self_eq_norm_sq_to_K]
    simp
    rw [← Complex.ofReal_pow,Complex.ofReal_re]
  apply (blockLoss hv hq).trans
  rw [blockExpect]
  simp only [l,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one,mul_sub,← mul_assoc]
  rw [mul_inv_cancel₀ (by positivity),one_mul]

theorem pureFromRows [Fintype ι] {v : Row σ} (hv : ‖v‖ = 1) (n : 0 < N)
    {q : ∀ J, Fin J → Many σ N} (unit : ∀ J j, ‖q J j‖ = 1) {o : ι → Op (Row σ)}
    (span : ray v ∈ Submodule.span ℝ (Set.range o))
    (conc : Tendsto (fun J => ‖err (average (average o N) J) (SpinCopy.coordinates o v)
      (tensor (q J))‖) atTop (𝓝 0)) :
    Tendsto (fun J => meanDefect (power v N) (q J)) atTop (𝓝 0) := by
  obtain ⟨r,hr⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp span
  have obs := observed (fun J => average (average o N) J) (fun J => tensor (q J))
    (fun J => tensorUnit (unit J)) _ conc
  have m : Tendsto (fun J => expect (block (block (ray v) N) J) (tensor (q J))) atTop (𝓝 1) := by
    have z : expect (ray v) v = 1 := by
      simp [expect,rayApply,inner_self_eq_norm_sq_to_K,hv]
    have eq : (∑ i, r i * SpinCopy.coordinates o v i) = 1 :=
      (SpinCopy.linearExpect o r v).symm.trans (by rw [hr,z])
    simp_rw [← hr,blockLinear,SpinCopy.linearExpect]
    rw [← eq]
    exact tendsto_finsetSum _ fun i _ => (obs i).const_mul (r i)
  have t := (m.const_sub 1).const_mul (N:ℝ)
  rw [sub_self,mul_zero] at t
  apply squeeze_zero' _ _ t
  · filter_upwards with J
    apply div_nonneg _ (by positivity)
    apply Finset.sum_nonneg
    intro j _
    rw [distance (normalized hv _) (unit J j)]
    positivity
  filter_upwards [eventually_gt_atTop 0] with J pos
  have a := Finset.sum_le_sum (s := Finset.univ) (fun i _ => rowLoss hv (unit J i) n)
  apply (div_le_div_of_nonneg_right a (by positivity : 0 ≤ (J:ℝ))).trans
  rw [blockExpect]
  simp only [tensorExpect _ (unit J),← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  exact le_of_eq (by field_simp)

end Gravity.ClockReadout
