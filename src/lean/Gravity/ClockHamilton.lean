module
public import Gravity.ClockPhaseSpace
public import Mathlib.Analysis.InnerProductSpace.Dual

/-! Canonical velocities for the actual finite complex Fourier modes. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockHamilton
open TorusModes SpinChart SpinRealization Filter Set Topology
open scoped ComplexInnerProductSpace ContDiff
attribute [local instance] InnerProductSpace.rclikeToReal
variable {m : ℕ} {R : Set (Modes m)} {H : Modes m → ℝ}
  {T : Slab} {Z : ℝ → Modes m}

def sharp (m : ℕ) : (Modes m →L[ℝ] ℝ) →L[ℝ] Modes m :=
  (-Complex.I) • (InnerProductSpace.toDual ℝ (Modes m)).symm.toContinuousLinearEquiv.toContinuousLinearMap

def vector (H : Modes m → ℝ) (z : Modes m) := sharp m (fderiv ℝ H z)

theorem evaluates (H : Modes m → ℝ) (z w : Modes m) :
    ⟪vector H z,w⟫.im = fderiv ℝ H z w := by
  let v := (InnerProductSpace.toDual ℝ (Modes m)).symm (fderiv ℝ H z)
  change ⟪-Complex.I • v,w⟫.im = _
  rw [inner_smul_left]
  have e : ⟪v,w⟫.re = fderiv ℝ H z w :=
    InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := Modes m)
  simp [Complex.mul_im,e]

theorem identifies (H : Modes m → ℝ) (z v : Modes m)
    (h : ∀ w, ⟪v,w⟫.im = fderiv ℝ H z w) : v = vector H z := by
  let w := v - vector H z
  have e : ⟪w,Complex.I • w⟫.im = 0 := by
    rw [show w = v - vector H z from rfl,inner_sub_left,Complex.sub_im,h,evaluates,sub_self]
  rw [inner_smul_right,inner_self_eq_norm_sq_to_K] at e
  have k : ⟪w,w⟫.re = 0 := by
    rw [inner_self_eq_norm_sq_to_K]
    simpa [Complex.mul_im] using e
  have k : ‖w‖ ^ 2 = 0 := (inner_self_eq_norm_sq (𝕜 := ℂ) w).symm.trans k
  simpa [w,sub_eq_zero] using k

theorem smooth (reg : SmoothNear R H) {z : Modes m} (hz : z ∈ R) :
    ContDiffAt ℝ 1 (vector H) z :=
  (sharp m).contDiff.contDiffAt.comp z
    ((reg z hz).self_of_nhds.fderiv_right (by simp))

variable {profile : TorusScheme.Profile} [TorusScheme.Coding profile]

theorem canonical (reg : SmoothNear R H) {z : Modes m} (hz : z ∈ R) :
    ∀ᶠ x in 𝓝 z, ClockLie.hamilton (TorusScheme.chart m) H (vector H) x := by
  filter_upwards [reg z hz] with x hx
  exact ⟨hx.differentiableAt (by simp),evaluates H x⟩

theorem velocity (sol : Trajectory (TorusScheme.chart m) R H Z T) {t : ℝ} (ht : t ∈ T.closed) :
    HasDerivAt Z (vector H (Z t)) t := by
  obtain ⟨_,v,d,h⟩ := sol t ht
  rw [← identifies _ _ v h]
  exact d

end Gravity.ClockHamilton
