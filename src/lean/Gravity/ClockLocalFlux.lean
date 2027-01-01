module
public import Gravity.ClockChart

/-! The local equations only give smooth fields on a neighbourhood.
A cutoff outside the support of both lapse tests suffices for integration
by parts. No continuation of a constraint solution is needed. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockKinetic
open MeasureTheory Filter Topology Set
open scoped ContDiff

theorem shrink {V U : Set Patch} (sub : V ⊆ U) {N : Patch → ℝ} (h : test V N) :
    test U N :=
  ⟨h.1,h.2.1,fun x hx => h.2.2 x (fun e => hx (sub e))⟩

theorem cutBracket {A : I → I → Patch → ℝ} {B : I → Patch → ℝ}
    {U : Set Patch} {N M : Patch → ℝ} (n : test U N) (m : test U M)
    {z : Patch → ℝ} (one : ∀ x ∈ U, z x = 1) :
    bracket (fun i j => z * A i j) (fun i => z * B i) N M = bracket A B N M := by
  have h (i : I) (x : Patch) (hx : x ∉ U) :
      Y N M i =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [n.2.2 x hx,m.2.2 x hx] with y hn hm
    simp [Y,lapsePair,hn,hm]
  refine Finset.sum_congr rfl fun i _ => congrArg₂ (· - ·) (Finset.sum_congr rfl fun j _ =>
    integral_congr_ae ?_) (integral_congr_ae ?_)
  · filter_upwards with x
    by_cases hx : x ∈ U
    · simp [one x hx]
    simp [partialD, (h i x hx).fderiv_eq (𝕜 := ℝ)]
  · filter_upwards with x
    by_cases hx : x ∈ U
    · simp [one x hx]
    simp [(h i x hx).self_of_nhds]

theorem localParts {A : I → I → Patch → ℝ} {B : I → Patch → ℝ}
    {x : Patch} (a : ∀ i j, ContDiffAt ℝ 1 (A i j) x) (b : ∀ i, ContDiffAt ℝ 1 (B i) x)
    {U : Set Patch} (hx : U ∈ 𝓝 x)
    (weak : ∀ N M, test U N → test U M → bracket A B N M = 0) (i : I) :
    divergence A B x i = 0 := by
  have h : ∀ᶠ y in 𝓝 x, (∀ j k, ContDiffAt ℝ 1 (A j k) y) ∧
      ∀ j, ContDiffAt ℝ 1 (B j) y :=
    (eventually_all.mpr fun j => eventually_all.mpr fun k => (a j k).eventually (by simp)).and
      (eventually_all.mpr fun j => (b j).eventually (by simp))
  obtain ⟨W,hw,wo,xw⟩ := mem_nhds_iff.mp (inter_mem hx h)
  obtain ⟨z,hz,_,one,outside⟩ := SpinSymbol.cutoff (K := {x}) isCompact_singleton wo
    (singleton_subset_iff.mpr xw)
  obtain ⟨V,hv,vo,xv⟩ := mem_nhds_iff.mp (inter_mem hx (one x rfl))
  have cut {f : Patch → ℝ} (r : ∀ y ∈ W, ContDiffAt ℝ 1 f y) : ContDiff ℝ 1 (z * f) := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y ∈ W
    · exact ((hz.of_le (by simp)).contDiffAt).mul (r y hy)
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [outside y hy] with t ht
    simp [ht]
  have A' (j k : I) := cut (f := A j k) (fun y hy => (hw hy).2.1 j k)
  have B' (j : I) := cut (f := B j) (fun y hy => (hw hy).2.2 j)
  have sub : V ⊆ U := fun _ h => (hv h).1
  have r := divergence_zero A' (fun j => (B' j).continuous) vo
    (fun N M n m => (cutBracket n m (z := z) (fun _ h => (hv h).2)).trans
      (weak N M (shrink sub n) (shrink sub m))) xv i
  have eq (f : Patch → ℝ) : z * f =ᶠ[𝓝 x] f := by
    filter_upwards [one x rfl] with t ht
    simp [ht]
  simpa only [divergence, partialD, (eq (B i)).self_of_nhds,
    fun j => (eq (A i j)).fderiv_eq (𝕜 := ℝ)] using r

end Gravity.ClockKinetic
