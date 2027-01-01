module
public import Gravity.ClockCoefficients
public import Gravity.ClockLocalProbe
public import Gravity.ClockProbeVariation
public import Gravity.TorusSummability

/-! Two independent four-component tests, with the common H⁶ budget
on the real Fourier basis. We use continuous functions for smearing. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockBall
open Filter Set Topology
open scoped ContDiff
open TorusParseval (K Torus)
open TorusModes
open HarmonicJets (Index)
open ClockProbe (Channel)
open TorusCharacters UnitAddTorus

abbrev Tests := Bool × Index → C(Torus,ℝ)

def direction (j : Channel) : Tests := Pi.single j.2 (ClockLocal.profile j.1)

theorem pointwise (k : K) (z : Torus) :
    ‖ClockLocal.profile k z‖ ≤ 2 * (factor 6 (k,0))⁻¹ := by
  have a : ‖mFourier k z‖ ≤ 1 := (ContinuousMap.norm_coe_le_norm _ _).trans_eq mFourier_norm
  change ‖(factor 6 (k,0))⁻¹ * ((mFourier k z).re - (mFourier k z).im)‖ ≤ _
  rw [norm_mul,Real.norm_of_nonneg (inv_nonneg.mpr (pos _ _).le),mul_comm]
  apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (pos _ _).le)
  rw [Real.norm_eq_abs]
  exact (abs_sub _ _).trans (by linarith [Complex.abs_re_le_norm (mFourier k z), Complex.abs_im_le_norm (mFourier k z)])

theorem profileNorm (k : K) : ‖ClockLocal.profile k‖ ≤ 2 * (factor 6 (k,0))⁻¹ :=
  ((ClockLocal.profile k).norm_le (mul_nonneg (by norm_num) (inv_nonneg.mpr
    (pos _ _).le))).mpr (pointwise k)

theorem spatial : Summable (fun k : K => ‖ClockLocal.profile k‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) profileNorm (Summable.mul_left 2 ?_)
  refine Summable.of_nonneg_of_le (fun _ => (inv_nonneg.mpr (pos _ _).le)) ?_
    (TorusSummability.three.mul_left (TorusSummability.constant^6))
  intro k
  convert TorusSummability.majorant (s := 3) (by decide) k 0 using 1
  simp only [factor,← inv_pow,← pow_mul]

theorem summable : Summable (fun j => ‖direction j‖) := by
  refine (summable_prod_of_nonneg (fun i => norm_nonneg _)).mpr
    ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
  simpa [direction,Pi.norm_single,tsum_fintype] using spatial.mul_left (Fintype.card (Bool × Index) : ℝ)

def unitBall : Set Tests := range (series direction)

theorem compactTests : IsCompact unitBall := isCompact_range (cont direction summable)

end Gravity.ClockBall
