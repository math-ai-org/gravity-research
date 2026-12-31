module
public import Gravity.TorusContinuous
public import Gravity.TorusSecond

/-! The pointwise first jet of position and velocity. Its five slots
are velocity, field, and the three spatial derivatives. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusLocal
open TorusModes TorusFrame TorusParseval TorusGraph TorusCoordinates
open TorusContinuous TorusWave TorusLegendre MeasureTheory

abbrev Point := Slot → Components
abbrev Fields := C(Torus,Point)
abbrev Args := H × H

def extract : Slot → Args →L[ℝ] H
  | none => .snd ℝ H H
  | some none => (lower 1).comp (.fst ℝ H H)
  | some (some i) => (TorusGradient.gradient i).comp (.fst ℝ H H)

variable {s : ℕ} (hs : 3 ≤ s)

def sample (hs : 3 ≤ s) : Args →L[ℝ] Fields :=
  let A := fun a => (realize hs).comp (extract a)
  let L : Args →ₗ[ℝ] Fields := {
    toFun := fun x => ⟨fun z a => A a x z,continuous_pi fun a => (A a x).continuous⟩
    map_add' := by
      intro x y
      apply ContinuousMap.ext
      intro z
      funext i
      exact congrArg (fun f : TorusContinuous.Fields => f z) (map_add (A i) x y)
    map_smul' := by
      intro r x
      apply ContinuousMap.ext
      intro z
      funext i
      exact congrArg (fun f : TorusContinuous.Fields => f z) (map_smul (A i) r x) }
  L.mkContinuous ‖A‖ fun x => by
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro z
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    exact fun a => ((A a x).norm_coe_le_norm z).trans (((A a).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (norm_le_pi_norm A a) (norm_nonneg _)))

theorem sampleValue (x : Args) (i : Slot) :
    ∀ᵐ z ∂volume48, sample hs x z i = TorusFrame.read s (extract i x) z :=
  represents hs (extract i x)

theorem jetValue (x : Args) (i : Slot) :
    TorusLagrangian.jet s x.1 x.2 i = lower s (extract i x) := by
  rcases i with (_|_|i)
  · exact TorusLagrangian.jetTime _ _ _
  · exact TorusLagrangian.jetField _ _ _
  · exact TorusLagrangian.jetSpace _ _ _ _

theorem jetRead (x : Args) :
    ∀ᵐ z ∂volume48, ∀ i, TorusFrame.read 0 (TorusLagrangian.jet s x.1 x.2 i) z = sample hs x z i := by
  filter_upwards [ae_all_iff.mpr (sampleValue hs x)] with z hz
  intro i
  rw [jetValue,← asZero,hz]

theorem fieldRead (x : Args) :
    ∀ᵐ z ∂volume48, sample hs x z (some none) = TorusFrame.read (s+1) x.1 z := by
  filter_upwards [sampleValue hs x (some none)] with z hz
  change sample hs x z (some none) = _ at hz
  rw [hz,asZero s,asZero (s+1)]
  change TorusFrame.read 0 (lower s (lower 1 x.1)) z = _
  rw [TorusBessel.add]

def density (B : ℝ) (e : Tetrad) (x : Point) :=
  HarmonicDensity.density B |e.R.det| (
    (∑ i : Axis, HarmonicDensity.direction (fun a => e.E a i.succ)
      ((frame e).forward (x (d i)))) +
    HarmonicDensity.direction (time e) ((frame e).forward (x none)))

def metric (u : Components) : Mat :=
  Matrix.of HarmonicJets.η + Matrix.of (raw u).1

theorem metricValue (x : Args) :
    ∀ᵐ z ∂volume48, metric (sample hs x z (some none)) = TorusCoordinates.metric s x.1 z := by
  filter_upwards [fieldRead hs x] with z hz
  rw [hz]
  rfl

variable {C : Coefficients} {B : ℝ} (A : TorusDensity.Atlas s C B)

theorem integral (x : Args) (h : x.1 ∈ A.region) :
    action s C x = ∫ z, density B (A.tetrad x.1 z) (sample hs x z) ∂volume48 := by
  apply (TorusDensity.integral (A.read _ h) x.2).2.trans
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr (sampleValue hs x)] with z hz
  simp only [density,hz]
  rfl

/-- The frame map depends only on the undifferentiated field value. -/
def Generated (e : Components → Tetrad) :=
  ∀ x : Args, x.1 ∈ A.region → ∀ᵐ z ∂volume48, A.tetrad x.1 z = e (sample hs x z (some none))

def integrand (B : ℝ) (e : Components → Tetrad) (x : Point) := density B (e (x (some none))) x

theorem localIntegral {e : Components → Tetrad} (g : Generated hs A e)
    (x : Args) (h : x.1 ∈ A.region) :
    action s C x = ∫ z, integrand B e (sample hs x z) ∂volume48 := by
  rw [integral hs A x h]
  apply integral_congr_ae
  filter_upwards [g x h] with z hz
  rw [hz]
  rfl

end Gravity.TorusLocal
