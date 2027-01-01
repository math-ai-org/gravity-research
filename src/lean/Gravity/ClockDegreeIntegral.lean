module
public import Gravity.ClockDegreeJet

/-! Extract a velocity coefficient after integrating. Only local
smoothness over the support of the test is used. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : ℝ × E → ℝ} {s : ℝ} {x : E}

variable {N : Patch → ℝ} {G : ℝ × Patch → ℝ}

theorem localSmear (n : Jet.smooth N) (c : HasCompactSupport N)
    (a : ∀ z ∈ tsupport N, ContDiffAt ℝ 1 G (s,z)) :
    HasDerivAt (fun t => ∫ z, N z * G (t,z)) (∫ z, N z * dt G (s,z)) s :=
  (Jet.smearDerivative (s := s) n c G a _ fun z hz =>
    sliceDt ((a z hz).differentiableAt one_ne_zero)).2

theorem degreeUnderIntegral (n : Jet.smooth N) (c : HasCompactSupport N)
    (a : ∀ z ∈ tsupport N, ContDiffAt ℝ ∞ G (s,z)) (k : ℕ) :
    iteratedDeriv k (fun t => ∫ z, N z * G (t,z)) s =
      ∫ z, N z * stage k G (s,z) := by
  induction k generalizing G with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ k ih =>
    have near := (show IsCompact (tsupport N) from c).eventually_forall_of_forall_eventually
      (x₀ := s) (P := fun t z => ContDiffAt ℝ 1 G (t,z))
      (fun z hz => ((a z hz).of_le (show 1 ≤ ∞ by simp)).eventually (by simp))
    have e : deriv (fun t => ∫ z, N z * G (t,z)) =ᶠ[𝓝 s] fun t => ∫ z, N z * dt G (t,z) :=
      near.mono fun _ h => (localSmear n c h).deriv
    rw [iteratedDeriv_succ',e.iteratedDeriv_eq k,ih (fun z hz => smoothDt (a z hz))]
    simp only [stage,Function.iterate_succ_apply]

theorem degreeIntegral (n : Jet.smooth N) (c : HasCompactSupport N)
    (a : ∀ z ∈ tsupport N, ContDiffAt ℝ ∞ G (s,z)) (k : ℕ) :
    iteratedDeriv k (fun t => ∫ z, N z * G (t,z)) s =
      ∫ z, N z * iteratedDeriv k (fun t => G (t,z)) s := by
  rw [degreeUnderIntegral n c a]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ tsupport N
  · rw [stageEq (a z hz)]
  simp [image_eq_zero_of_notMem_tsupport hz]

end Gravity.ClockRecursion
