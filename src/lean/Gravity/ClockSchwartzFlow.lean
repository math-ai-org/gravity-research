module
public import Gravity.ClockFlowSmooth

/-! A smooth family of symbols supported in a fixed compact set is
continuous for the Schwartz topology. Control every weighted derivative
on that compact set before taking a supremum over phase space. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockFlow
open Filter Set Topology Metric
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {v : E → E} {X : ℝ → E → E}

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem derivatives {f : P → E → ℂ} (a : ContDiff ℝ ∞ (Function.uncurry f)) (n : ℕ) :
    ContDiff ℝ ∞ (fun p : P × E => iteratedFDeriv ℝ n (f p.1) p.2) := by
  induction n with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp,Function.comp_apply]
    exact (continuousMultilinearCurryFin0 ℝ E ℂ).symm.contDiff.comp a
  | succ n ih =>
    let g := fun p : P × E => iteratedFDeriv ℝ n (f p.1)
    have h : ContDiff ℝ ∞ (Function.uncurry g) :=
      ih.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
    simp only [iteratedFDeriv_succ_eq_comp_left,Function.comp_apply]
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => E) ℂ).symm.contDiff.comp
      (h.fderiv (n := ∞) contDiff_snd (by simp))

theorem regular {F : P → SchwartzMap E ℂ} {K : Set E}
    (c : IsCompact K) (b : ∀ t, tsupport (F t) ⊆ K)
    (a : ContDiff ℝ ∞ (fun p : P × E => F p.1 p.2)) : Continuous F := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply ((schwartz_withSeminorms ℝ E ℂ).tendsto_nhds F (F t)).mpr
  rintro ⟨k,n⟩ ε hε
  let D := fun p : P × E => iteratedFDeriv ℝ n (F p.1) p.2
  let R := fun p : P × E => ‖p.2‖ ^ k * ‖D p - D (t,p.2)‖
  have cd : Continuous D := (derivatives (f := fun t => F t) a n).continuous
  have r : Continuous R := continuous_snd.norm.pow k |>.mul
    (cd.sub (cd.comp (continuous_const.prodMk continuous_snd))).norm
  have u := c.eventually_forall_of_forall_eventually (x₀ := t)
    (P := fun s x => R (s,x) < ε/2) (fun x _ => (r.continuousAt (x := (t,x))).eventually
      (gt_mem_nhds (by simpa [R] using half_pos hε)))
  filter_upwards [u] with s hs
  refine lt_of_le_of_lt (SchwartzMap.seminorm_le_bound ℝ k n (F s - F t) (half_pos hε).le ?_)
    (half_lt_self hε)
  intro x
  by_cases l : x ∈ K
  · change ‖x‖^k * ‖iteratedFDeriv ℝ n (⇑(F s) - ⇑(F t)) x‖ ≤ _
    rw [iteratedFDeriv_sub_apply ((F s).smooth n).contDiffAt ((F t).smooth n).contDiffAt]
    exact (hs x l).le
  have no : x ∉ tsupport (iteratedFDeriv ℝ n ⇑(F s - F t)) := fun hx =>
    l (union_subset (b s) (b t) (tsupport_sub (F s) (F t) (tsupport_iteratedFDeriv_subset n hx)))
  rw [image_eq_zero_of_notMem_tsupport no,norm_zero,mul_zero]
  exact (half_pos hε).le

variable [FiniteDimensional ℝ E]

theorem transport (q : Solves v X) (d : ContDiff ℝ ∞ v) (k : HasCompactSupport v)
    (f : SchwartzMap E ℂ) (hf : HasCompactSupport f) :
    ∃ Y : ℝ → SchwartzMap E ℂ, Continuous Y ∧ ∀ t x, Y t x = f (X t x) := by
  have c := IsCompact.union (show IsCompact (tsupport f) from hf)
    (show IsCompact (tsupport v) from k)
  have b (t : ℝ) : tsupport (⇑f ∘ X t) ⊆ tsupport f ∪ tsupport v := by
    apply closure_minimal _ c.isClosed
    intro x hx
    by_cases e : v x = 0
    · change f (X t x) ≠ 0 at hx
      rw [q.fixed d t e] at hx
      exact Or.inl (subset_closure hx)
    exact Or.inr (subset_closure e)
  have a (t : ℝ) : HasCompactSupport (⇑f ∘ X t) := c.of_isClosed_subset
    (isClosed_tsupport _) (b t)
  have u : ContDiff ℝ ∞ f := f.smooth ⊤
  exact ⟨fun t => (a t).toSchwartzMap (u.comp (spatial q d k t)),
    regular c b (u.comp (smooth q d k)),fun _ _ => rfl⟩

end Gravity.ClockFlow
