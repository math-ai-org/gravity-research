module
public import Gravity.ClockGaugeMomentum

/-! At a harmonic background the variation of the coefficient of the
clock covector drops out. The remaining four-by-four map is invertible. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockADM
open TorusConnection TorusShiftRate TorusDensitized TorusCotangent TorusNormalTrace
open TorusJetCoefficients (pairing flux)
open TorusADM (Split space Shift Spatial normal)
open TorusCoordinates (Mat)
open TorusPivot (Symmetric)
open HarmonicJets (Index Vec)
open scoped Matrix.Norms.Operator Matrix ContDiff Topology
variable {G : Mat} {N : ℝ} {β : Shift} {A C : Tensor}
open TorusJetDensity TorusTranslationForm
open TorusFrame (Components)
open TorusCoefficients (order)
open TorusSpacetime (Field)
open TorusParseval (Torus)
open TorusHamiltonian (metric mom)
open TorusModes (Phase)
open TorusADMOpen (lapse)
open Filter

def test (N : ℝ) (β : Shift) (v : Vec) : Vec :=
  Fin.cons (N * v 0) (fun i => v i.succ + β i * v 0)

theorem onto (a : Split G N β) (v : Vec) : row G (test N β v) = v := by
  rw [row,readLapse a,readShift a]
  have l := a.lapse.ne'
  funext i
  cases i using Fin.cases <;> simp [along,test,normal,l]
  ring

theorem nondegenerate (a : Split G N β) (s : Symmetric G) {B : ℝ} (nz : B ≠ 0)
    (v : Vec) : (∀ f, multiplier B G v f = 0) ↔ v = 0 := by
  have k : -B * H G 0 0 ≠ 0 := by
    rw [ratio a s]
    exact mul_ne_zero (neg_ne_zero.mpr nz) (div_ne_zero
      (neg_ne_zero.mpr (Real.sqrt_pos.mpr a.positive.det_pos).ne') a.lapse.ne')
  refine ⟨fun h => ?_,fun e f => by simp [multiplier,e]⟩
  funext i
  have e := (mul_eq_zero.mp (h (test N β (Pi.single i 1)))).resolve_left k
  rw [onto a] at e
  simpa [dotProduct,Pi.single_apply] using e

theorem smoothLapse (a : Split G N β) : ContDiffAt ℝ ∞ lapse G := by
  have b := smoothShift a.positive.isUnit
  have w : ContDiffAt ℝ ∞ TorusADMOpen.square G := by
    have l : ContDiffAt ℝ ∞ (fun Y : Mat => Y 0 0) G := (entry 0 0).contDiff.contDiffAt
    apply ContDiffAt.sub _ l
    simp only [dotProduct,Matrix.mulVec]
    have q := smoothSpace.contDiffAt (x := G)
    exact ContDiffAt.sum fun i _ => (contDiffAt_pi.mp b i).mul
      (ContDiffAt.sum fun j _ => (by
        have h : ContDiffAt ℝ ∞ (fun Y : Mat => space Y i j) G :=
          (entry i.succ j.succ).contDiff.contDiffAt
        exact h.mul (contDiffAt_pi.mp b j)))
  exact w.sqrt (by rw [TorusADMOpen.identify a]; exact pow_ne_zero 2 a.lapse.ne')

theorem smoothRow (a : Split G N β) (f : Vec) : ContDiffAt ℝ ∞ (fun Y => row Y f) G := by
  have h := smoothShift a.positive.isUnit
  have e : ContDiffAt ℝ ∞ (fun Y => normal (shift Y)) G := by
    apply contDiffAt_pi.mpr
    intro i
    cases i using Fin.cases with
    | zero => exact contDiffAt_const
    | succ j => exact (contDiffAt_pi.mp h j).neg
  exact ((contDiffAt_const.div (smoothLapse a) (by rw [readLapse a]; exact a.lapse.ne')).smul e).add
    contDiffAt_const

theorem variationZero {f g : ℝ → ℝ} {v : ℝ} (a : ContinuousAt f 0)
    (b : HasDerivAt g v 0) (z : g 0 = 0) :
    HasDerivAt (fun r => f r * g r) (f 0 * v) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at b ⊢
  refine ((a.tendsto.mono_left nhdsWithin_le_nhds).mul b).congr' ?_
  filter_upwards with r
  simp [z,smul_eq_mul,mul_left_comm]

theorem differential {Y : ℝ → Mat} (a : Split (Y 0) N β) (s : Symmetric (Y 0))
    (d : ContinuousAt Y 0) {c : ℝ → Vec} {v : Vec} (h : HasDerivAt c v 0)
    (z : c 0 = 0) (B : ℝ) (f : Vec) :
    HasDerivAt (fun r => multiplier B (Y r) (c r) f) (multiplier B (Y 0) v f) 0 := by
  have m := (smoothRow a f).continuousAt.comp d
  have e : HasDerivAt (fun r => row (Y r) f ⬝ᵥ c r) (row (Y 0) f ⬝ᵥ v) 0 :=
    HasDerivAt.fun_sum fun i _ => variationZero (continuousAt_pi.mp m i)
      (hasDerivAt_pi.mp h i) (by simp [z])
  exact variationZero (continuousAt_const.mul ((entry 0 0).continuous.continuousAt.comp
    ((TorusDensitized.smooth (negative a s)).continuousAt.comp d))) e (by simp [z])

end Gravity.ClockADM
