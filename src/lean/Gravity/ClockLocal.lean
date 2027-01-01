module
public import Gravity.ClockKinetic
public import Gravity.ScalarLocalization

/-! Localizing the weak displacement bracket inside a coordinate patch.
Both lapse tests vanish on a neighbourhood of the complement. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockKinetic
open MeasureTheory Filter Topology Set
open scoped ContDiff

abbrev Patch := SpinFourier.Space I

def test (U : Set Patch) (N : Patch → ℝ) :=
  ContDiff ℝ ∞ N ∧ HasCompactSupport N ∧ ∀ x ∉ U, ∀ᶠ y in 𝓝 x, N y = 0

def lapsePair (N M : Patch → ℝ) (x : Patch) (j : I) :=
  N x * fderiv ℝ M x (EuclideanSpace.single j 1) -
    M x * fderiv ℝ N x (EuclideanSpace.single j 1)

def smear (v : Patch → I → ℝ) (N M : Patch → ℝ) :=
  ∫ x, ∑ j, lapsePair N M x j * v x j

theorem lapsetest (N : Patch → ℝ) (h : ContDiff ℝ ∞ N) (i j : I) (x : Patch) :
    lapsePair N (N * (EuclideanSpace.proj (𝕜 := ℝ) i : Patch → ℝ)) x j =
      if j = i then N x ^ 2 else 0 := by
  let l : Patch →L[ℝ] ℝ := EuclideanSpace.proj i
  have t := ((h.differentiable (by simp) x).hasFDerivAt.mul l.hasFDerivAt).fderiv
  unfold lapsePair
  rw [t]
  simp [l, EuclideanSpace.single, PiLp.single_apply, eq_comm (a := j) (b := i)]
  split <;> ring

theorem weakLocal {U : Set Patch} (op : IsOpen U) {v : Patch → I → ℝ}
    (reg : ∀ i, ContinuousOn (fun x => v x i) U)
    (weak : ∀ N M, test U N → test U M → smear v N M = 0) {x : Patch} (hx : x ∈ U)
    (i : I) : v x i = 0 := by
  obtain ⟨b, hb, bc, one, outside⟩ := SpinSymbol.cutoff (K := {x}) isCompact_singleton op
    (singleton_subset_iff.mpr hx)
  let F := fun y => (b y)^2 * v y i
  have hc : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro y
    by_cases h : y ∈ U
    · exact (hb.continuous.continuousAt.pow 2).mul ((reg i).continuousAt (op.mem_nhds h))
    · apply (continuousAt_const (y := (0:ℝ))).congr
      filter_upwards [outside y h] with z hz
      simp [F, hz]
  have value : F x = 0 := by
    refine ScalarLocalization.localize (μ := volume) hc ?_ x
    intro ζ hζ _
    let N := ζ * b
    let l : Patch →L[ℝ] ℝ := EuclideanSpace.proj i
    have hn : test U N := by
      refine ⟨hζ.mul hb, bc.mul_left, fun y hy => ?_⟩
      filter_upwards [outside y hy] with z hz
      simp [N,hz]
    have hm : test U (N * (l : Patch → ℝ)) := by
      refine ⟨hn.1.mul l.contDiff, hn.2.1.mul_right, fun y hy => ?_⟩
      filter_upwards [hn.2.2 y hy] with z hz
      simp [hz]
    refine Eq.trans ?_ (weak _ _ hn hm)
    apply integral_congr_ae
    filter_upwards with y
    simp only [l, lapsetest N hn.1, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, F, N, Pi.mul_apply]
    ring
  simpa [F, (one x rfl).self_of_nhds] using value

end Gravity.ClockKinetic
