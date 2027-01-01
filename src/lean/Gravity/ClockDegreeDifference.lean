module
public import Gravity.ClockDegreeExtraction

/-! Subtract weak identities only where both integrals exist. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : ℝ × E → ℝ} {s : ℝ} {x : E}
variable {base u v : Patch → E} {ρ : Patch → ℝ}
variable {G : ℝ × E → ℝ}

theorem lawIntegrable (n : Jet.smooth ρ) (c : HasCompactSupport ρ)
    (a : ∀ y, ContDiffAt ℝ ∞ F (0,base y))
    (b : ContDiff ℝ ∞ base) (i : ContDiff ℝ ∞ u) (j : ContDiff ℝ ∞ v) :
    ∀ᶠ t in 𝓝 (0:ℝ), Integrable (fun y => ρ y * law F (base y) (u y) (v y) t) := by
  let L := fun p : ℝ × Patch => law F (base p.2) (u p.2) (v p.2) p.1
  have s (y) : ContDiffAt ℝ ∞ L (0,y) :=
    smoothLaw (a y) b.contDiffAt i.contDiffAt j.contDiffAt
  have near := (show IsCompact (tsupport ρ) from c).eventually_forall_of_forall_eventually
    (x₀ := (0:ℝ)) (P := fun t z => ContDiffAt ℝ 1 L (t,z))
    (fun z _ => ((s z).of_le (show 1 ≤ ∞ by simp)).eventually (by simp))
  filter_upwards [near] with t ht
  apply Continuous.integrable_of_hasCompactSupport _ c.mul_right
  apply continuous_iff_continuousAt.mpr
  intro y
  by_cases hy : y ∈ tsupport ρ
  · exact n.continuous.continuousAt.mul ((ht y hy).continuousAt.comp
      (continuousAt_const.prodMk_nhds continuousAt_id))
  apply (continuousAt_const (y := (0:ℝ))).congr
  filter_upwards [(isClosed_tsupport ρ).isOpen_compl.mem_nhds hy] with x hx
  simp [image_eq_zero_of_notMem_tsupport hx]

theorem subtractLaws (n : Jet.smooth ρ) (c : HasCompactSupport ρ)
    (a : ∀ y, ContDiffAt ℝ ∞ F (0,base y)) (d : ∀ y, ContDiffAt ℝ ∞ G (0,base y))
    (b : ContDiff ℝ ∞ base) (i : ContDiff ℝ ∞ u) (j : ContDiff ℝ ∞ v)
    (l : ∀ᶠ t in 𝓝 0, integrated F base u v ρ t = 0)
    (r : ∀ᶠ t in 𝓝 0, integrated G base u v ρ t = 0) :
    ∀ᶠ t in 𝓝 0, integrated (F-G) base u v ρ t = 0 := by
  have near {A : ℝ × E → ℝ} (h : ∀ y, ContDiffAt ℝ ∞ A (0,base y)) :
      ∀ᶠ t in 𝓝 (0:ℝ), ∀ y ∈ tsupport ρ, DifferentiableAt ℝ A (t,base y) := by
    apply (show IsCompact (tsupport ρ) from c).eventually_forall_of_forall_eventually
    intro y _
    have g := (continuous_fst.prodMk (b.continuous.comp continuous_snd) :
      Continuous (fun p : ℝ × Patch => (p.1,base p.2)))
    exact ((g.tendsto (0,y)).eventually (((h y).of_le
      (show 1 ≤ ∞ by simp)).eventually (by simp))).mono fun _ h' => h'.differentiableAt one_ne_zero
  filter_upwards [lawIntegrable n c a b i j,lawIntegrable n c d b i j,l,r,near a,near d]
    with t hf hg hl hr df dg
  have eq : integrated (F-G) base u v ρ t =
      integrated F base u v ρ t - integrated G base u v ρ t := by
    unfold integrated
    rw [← integral_sub hf hg]
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy : y ∈ tsupport ρ
    · have eval (A B : (ℝ × E) →L[ℝ] ℝ) (p : ℝ × E) : (A-B) p = A p - B p := rfl
      simp only [law,dx,fderiv_sub (df y hy) (dg y hy),eval]
      ring
    simp [image_eq_zero_of_notMem_tsupport hy]
  rw [eq,hl,hr,sub_zero]

end Gravity.ClockRecursion
