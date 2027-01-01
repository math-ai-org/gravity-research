module
public import Gravity.ClockDegreeBalance

/-! Take coefficients of a weak displacement equation on a patch. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : ℝ × E → ℝ} {s : ℝ} {x : E}
variable {base u v : Patch → E} {ρ : Patch → ℝ}

def integrated (F : ℝ × E → ℝ) (base u v : Patch → E) (ρ : Patch → ℝ) (t : ℝ) :=
  ∫ y, ρ y * law F (base y) (u y) (v y) t

theorem smoothLaw {y : Patch} (a : ContDiffAt ℝ ∞ F (0,base y))
    (b : ContDiffAt ℝ ∞ base y) (i : ContDiffAt ℝ ∞ u y) (j : ContDiffAt ℝ ∞ v y) :
    ContDiffAt ℝ ∞ (fun p : ℝ × Patch => law F (base p.2) (u p.2) (v p.2) p.1) (0,y) := by
  have f := (a.fderiv_right (m := ∞) (by simp)).comp (0,y)
    (contDiffAt_fst.prodMk (b.comp _ contDiffAt_snd))
  exact ((contDiffAt_fst.pow 2).mul (f.clm_apply (contDiffAt_const.prodMk
    (i.comp _ contDiffAt_snd)))).sub (f.clm_apply (contDiffAt_const.prodMk
      (j.comp _ contDiffAt_snd)))

theorem integratedLaw (n : Jet.smooth ρ) (c : HasCompactSupport ρ)
    (a : ∀ y ∈ tsupport ρ, ContDiffAt ℝ ∞ F (0,base y))
    (b : ContDiff ℝ ∞ base) (i : ContDiff ℝ ∞ u) (j : ContDiff ℝ ∞ v)
    (silent : ∀ᶠ t in 𝓝 0, integrated F base u v ρ t = 0) (k : ℕ) :
    (∫ y, ρ y * (k.choose 2 * 2 * fderiv ℝ (slice F (k-2)) (base y) (u y) -
      fderiv ℝ (slice F k) (base y) (v y))) = 0 := by
  let G := fun p : ℝ × Patch => law F (base p.2) (u p.2) (v p.2) p.1
  have s : ∀ y ∈ tsupport ρ, ContDiffAt ℝ ∞ G (0,y) := fun y hy =>
    smoothLaw (a y hy) b.contDiffAt i.contDiffAt j.contDiffAt
  have eq : integrated F base u v ρ =ᶠ[𝓝 0] fun _ => 0 := silent
  have h := degreeIntegral n c s k
  change iteratedDeriv k (integrated F base u v ρ) 0 = _ at h
  rw [eq.iteratedDeriv_eq] at h
  have zero : iteratedDeriv k (fun _ : ℝ => (0:ℝ)) 0 = 0 := by
    cases k <;> simp
  rw [zero] at h
  refine Eq.trans ?_ h.symm
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ tsupport ρ
  · exact congrArg (ρ y * ·) (degreeLaw (a y hy) k (u y) (v y)).symm
  simp [image_eq_zero_of_notMem_tsupport hy]

end Gravity.ClockRecursion
