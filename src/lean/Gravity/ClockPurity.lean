module
public import Gravity.ClockIndependent

/-! Convergence against phase-invariant observables from a mean pure-state
defect. Compactness gives a uniform estimate even as the observable varies. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockReadout
open SpinWave SpinFourier SpinRows Set Filter Topology ClockSymbol
open scoped ComplexInnerProductSpace ComplexConjugate

variable {σ ι : Type} [Fintype σ] {N : ℕ}

def defect (v q : Row σ) := 1 - ‖⟪v,q⟫‖^2

def meanDefect (v : Row σ) (q : Fin N → Row σ) := (∑ j, defect v (q j)) / N

theorem distance {v q : Row σ} (hv : ‖v‖ = 1) (hq : ‖q‖ = 1) :
    defect v q = ‖q - ⟪v,q⟫ • v‖^2 := by
  rw [norm_sub_sq (𝕜 := ℂ),inner_smul_right,norm_smul,hv,hq,
    ← inner_conj_symm q v, mul_comm (⟪v,q⟫)]
  rw [Complex.conj_mul',← Complex.ofReal_pow]
  change 1 - ‖⟪v,q⟫‖^2 = 1^2 - 2*((↑(‖⟪v,q⟫‖^2 : ℝ) : ℂ).re) + (‖⟪v,q⟫‖*1)^2
  rw [Complex.ofReal_re]
  ring

theorem penalty {E : Type*} [TopologicalSpace E] {K : Set E} (hk : IsCompact K)
    {d g : E → ℝ} (cd : Continuous d) (cg : Continuous g)
    (pos : ∀ x ∈ K, 0 ≤ d x) (zero : ∀ x ∈ K, d x = 0 → g x = 0)
    {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, |g x| ≤ ε + C * d x := by
  let S := K ∩ {x | ε ≤ |g x|}
  have hs : IsCompact S := hk.inter_right (isClosed_le continuous_const cg.abs)
  have hd (x) (h : x ∈ S) : 0 < d x := by
    apply (pos x h.1).lt_of_ne
    intro e
    have k := h.2
    simp [zero x h.1 e.symm,he.not_ge] at k
  by_cases h : S.Nonempty
  · obtain ⟨y,hy,m⟩ := hs.exists_isMaxOn h (cg.abs.continuousOn.div cd.continuousOn
      fun z hz => (hd z hz).ne')
    have n := div_nonneg (abs_nonneg (g y)) (hd y hy).le
    refine ⟨_,n,fun x hx => ?_⟩
    by_cases s : ε ≤ |g x|
    · have hx' : x ∈ S := ⟨hx,s⟩
      exact ((div_le_iff₀ (hd x hx')).mp (m hx')).trans (le_add_of_nonneg_left he.le)
    exact (le_of_not_ge s).trans (le_add_of_nonneg_right (mul_nonneg n (pos x hx)))
  refine ⟨0,le_rfl,fun x hx => ?_⟩
  rw [zero_mul,add_zero]
  exact le_of_not_ge fun h' => h ⟨x,hx,h'⟩

theorem pureAverage {D : Type*} [TopologicalSpace D] {p : ℕ → D} {p₀ : D}
    (lim : Tendsto p atTop (𝓝 p₀)) (F : D → Row σ → ℝ)
    (reg : Continuous (Function.uncurry F))
    (phase : ∀ a (v : Row σ) (z : ℂ), ‖z‖ = 1 → F a (z • v) = F a v)
    {v : Row σ} (hv : ‖v‖ = 1) {q : ∀ J, Fin J → Row σ}
    (unit : ∀ J j, ‖q J j‖ = 1)
    (pure : Tendsto (fun J => meanDefect v (q J)) atTop (𝓝 0)) :
    Tendsto (fun J => (∑ j, F (p J) (q J j)) / J) atTop (𝓝 (F p₀ v)) := by
  let K := Set.insert p₀ (Set.range p) ×ˢ Metric.sphere (0:Row σ) 1
  have hk : IsCompact K := lim.isCompact_insert_range.prod (isCompact_sphere _ _)
  have mem (x : D × Row σ) (h : x ∈ K) : ‖x.2‖ = 1 := by
    simpa [Metric.mem_sphere] using h.2
  let g := fun x : D × Row σ => F x.1 x.2 - F x.1 v
  let d := fun x : D × Row σ => defect v x.2
  have nonneg (x : D × Row σ) (h : x ∈ K) : 0 ≤ d x := by
    unfold d
    rw [distance hv (mem x h)]
    positivity
  have nil (x : D × Row σ) (h : x ∈ K) (hd : d x = 0) : g x = 0 := by
    have e : ‖⟪v,x.2⟫‖ = 1 := by
      unfold d defect at hd
      nlinarith [norm_nonneg (⟪v,x.2⟫)]
    have z := hd
    unfold d at z
    rw [distance hv (mem x h), sq_eq_zero_iff,norm_eq_zero,sub_eq_zero] at z
    exact sub_eq_zero.mpr ((congrArg (F x.1) z).trans (phase _ v _ e))
  have cf : Tendsto (fun j => F (p j) v) atTop (𝓝 (F p₀ v)) :=
    (reg.tendsto _).comp (lim.prodMk_nhds tendsto_const_nhds)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have cg : Continuous g := reg.sub (reg.comp (continuous_fst.prodMk continuous_const))
  obtain ⟨C,_,le⟩ := penalty hk (d := d) (by unfold d defect; fun_prop) cg nonneg nil
    (show 0 < ε/3 by positivity)
  have small := ((pure.const_mul C).add (cf.sub_const (F p₀ v)).abs)
  simp only [mul_zero,sub_self,abs_zero,add_zero] at small
  filter_upwards [small.eventually (gt_mem_nhds (show 0 < ε/2 by positivity)),
    eventually_gt_atTop 0] with J sm pos
  have pJ : 0 < (J:ℝ) := by positivity
  have a := Finset.sum_le_sum (s := Finset.univ) (fun i _ => le (p J,q J i)
    ⟨Set.mem_insert_of_mem _ (Set.mem_range_self _), by simp [unit]⟩)
  have h := (Finset.abs_sum_le_sum_abs _ _).trans a
  simp only [g,d,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  have t := div_le_div_of_nonneg_right h pJ.le
  rw [← abs_of_pos pJ,← abs_div] at t
  simp only [abs_of_pos pJ,sub_div,add_div,mul_div_assoc,
    mul_div_cancel_left₀ _ pJ.ne'] at t
  rw [Real.dist_eq]
  unfold meanDefect at sm
  apply (abs_sub_le _ (F (p J) v) _).trans_lt
  linarith

end Gravity.ClockReadout
