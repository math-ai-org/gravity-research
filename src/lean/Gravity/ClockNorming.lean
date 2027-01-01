module
public import Gravity.ClockModeTests

/-! At fixed cutoff the row space is finite dimensional. Finitely many
points of a dense set control the sup norm on its image in C(X,ℂ).
The points are chosen before the covariance and the state. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockBall
open Filter Set Topology
open scoped ContDiff

variable {X E A : Type} [TopologicalSpace X] [CompactSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem norming (L : E →ₗ[ℝ] C(X, ℂ)) (d : A → X) (hd : DenseRange d) (i₀ : A) :
    ∃ s : Finset A, ∀ z x, ∃ i ∈ s, ‖L z x‖ ≤ 2 * ‖L z (d i)‖ := by
  classical
  let := LinearMap.finiteDimensional_range L
  let := FiniteDimensional.proper_real L.range
  let U := fun i => {f : L.range | 1/2 < ‖f.val (d i)‖}
  have o (i) : IsOpen (U i) := isOpen_lt continuous_const
    (((ContinuousMap.evalCLM ℝ (M := ℂ) (d i)).continuous.comp continuous_subtypeVal).norm)
  have c : Metric.sphere (0 : L.range) 1 ⊆ ⋃ i, U i := by
    intro f hf
    simp only [Metric.mem_sphere,dist_zero_right] at hf
    by_contra hn
    have h : ∀ x, ‖f.val x‖ ≤ 1/2 := by
      intro x
      refine hd.induction_on x ?_ ?_
      · exact isClosed_le f.val.continuous.norm continuous_const
      · exact fun i => le_of_not_gt (fun hi => hn (mem_iUnion.mpr ⟨i,hi⟩))
    have l : ‖f‖ ≤ 1/2 := (f.val.norm_le (by norm_num)).mpr h
    linarith
  obtain ⟨s,hs⟩ := (isCompact_sphere _ _).elim_finite_subcover U o c
  refine ⟨insert i₀ s,fun z x => ?_⟩
  by_cases e : L z = 0
  · exact ⟨i₀,Finset.mem_insert_self _ _,by simp [e]⟩
  let f : L.range := ⟨L z,z,rfl⟩
  have pos : 0 < ‖f‖ := norm_pos_iff.mpr (fun eq => e (congrArg Subtype.val eq))
  have b : ‖f‖⁻¹ • f ∈ Metric.sphere (0 : L.range) 1 := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ pos.ne']
  obtain ⟨i,k⟩ := mem_iUnion.mp (hs b)
  obtain ⟨hi,h⟩ := mem_iUnion.mp k
  change 1/2 < ‖‖f‖⁻¹ • L z (d i)‖ at h
  rw [norm_smul,Real.norm_of_nonneg (by positivity),lt_inv_mul_iff₀ pos] at h
  refine ⟨i,Finset.mem_insert_of_mem hi,(ContinuousMap.norm_coe_le_norm (L z) x).trans ?_⟩
  change ‖f‖ ≤ _
  linarith

end Gravity.ClockBall
