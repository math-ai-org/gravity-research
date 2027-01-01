module
public import Gravity.ClockPositionLaw

/-! Configuration-only tests recover the momentum response. The
integrand is tested against each normalized Fourier mode before
being set to zero at a point. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockTranslation
open TorusFrame (Components)
open TorusLocal (Point)
open TorusWave (d Axis)
open Filter Topology
open scoped ContDiff
variable {q e u v : Components} {A S : Components → ℝ}
  {x y z : ℝ → Components} {p a b : Point} {B : ℝ}
open TorusCoordinates (Mat)
open TorusADM (Split Shift Spatial space)
open TorusTranslationForm (encode smoothShift)
open TorusJetDensity (base unpack)
open TorusCotangent (shift)
open TorusDensitized (H entry)
open TorusLocal (metric)
open HarmonicJets (Index Vec)
open scoped Matrix.Norms.Operator Matrix
variable {N : ℝ} {β : Shift}
open TorusParseval (Torus volume48 K Component)
open TorusModes (Phase symplectic lower)
open TorusTail (smoother)
open ClockLocal (site line)
open TorusGenerator (axis)
open TorusCoefficients (order)
open MeasureTheory Set
variable {s : ℕ} (h : 6 ≤ s) {P U W : Phase}
open ClockSlice (valid)
variable {h : 6 ≤ s}
open TorusContinuous (asZero)
open TorusBessel (add)
open TorusSynthesis (lowerZero)
open scoped RealInnerProductSpace
open ClockADM (assemble vertical row spatial readLapse)
open TorusCotangent (readShift lift)
open TorusADMOpen (lapse)
open TorusDensitized (entry)
open TorusTranslationForm (smoothSpace)
open ClockProbe (probe)
open ClockLocal (unit)
open TorusCoefficients (average)
open TorusComposition (compose)
variable {w : Data} {j : K × Index}
open ClockSpatial (probeField probeSmooth)
open TorusSpacetime (state)
open TorusChain (position)

def correction (h : 6 ≤ s) (B : ℝ) (P : Phase) (j : K × Index) (z : Torus)
    (v : Components) :=
  probe j.1 z * translated B (site h P z) (vary (time (unit j.2)) (value h P z) v)

def response (h : 6 ≤ s) (B : ℝ) (P U : Phase) (j : K × Index) (z : Torus)
    (v : Components) :=
  delta B (site h P z) (site h U z) v + correction h B P j z v

theorem correctionCont (k : valid (order h) P) {V : Torus → Components} (c : Continuous V)
    (B : ℝ) (j : K × Index) : Continuous (fun z => correction h B P j z (V z)) := by
  have m : Continuous (fun z => vary (time (unit j.2)) (value h P z)) :=
    continuous_iff_continuousAt.mpr fun z =>
      ((smoothDirection (q := value h P z) (k z) (time (unit j.2))).continuousAt_fderiv
        (by simp)).comp (cont h P).continuousAt
  exact (ClockLocal.profile j.1).continuous.mul (formCont k B (m.clm_apply c))

theorem weakResponse (k : valid (order h) P) (a : Generates h B P U j) (W : Phase) :
    (∫ z, response h B P U j z (value h W z) ∂volume48) = 0 := by
  have m := a W
  rw [canonical (h := h) k B,action (h := h) k] at m
  have c := finite (correctionCont (h := h) k (cont h W) B j)
  have d := finite (deltaCont (h := h) k B W (cont h U))
  have e := finite (deltaCont (h := h) k B U (cont h W))
  have l (z : Torus) :
      probe j.1 z * rate B (time (unit j.2)) (site h P z) (site h W z) =
        delta B (site h P z) (site h W z) (value h U z) +
          correction h B P j z (value h W z) := by
    rw [positionLaw k a z,rate,mul_add]
    congr 1
    exact (map_smul (linear (p := site h P z) (k z) B (site h W z))
      (probe j.1 z) (direction (value h P z) (time (unit j.2)))).symm
  simp only [l] at m
  rw [integral_add d c] at m
  unfold response
  rw [integral_add e c]
  linarith only [m]

theorem responseLaw (k : valid (order h) P) (a : Generates h B P U j)
    (z : Torus) (v : Components) : response h B P U j z v = 0 := by
  have c : Continuous (fun y => response h B P U j y v) :=
    (deltaCont (h := h) k B U (continuous_const (y := v))).add (correctionCont (h := h) k continuous_const B j)
  apply ClockProbe.separate c _ z
  intro m
  refine Eq.trans (integral_congr_ae ?_) (weakResponse k a (positionTest s m v))
  filter_upwards with y
  rw [testValue h,response,response,correction,correction,mul_add,map_smul]
  change _ = linear (p := site h P y) (k y) B (site h U y) (probe m y • v) +
    _ * form B (site h P y) (_ • _)
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_left_comm (probe j.1 y)]
  rfl

theorem stationary (k : valid (order h) P) (a : Generates h B P U j)
    (z : Torus) (b : w.1.IsSymm) : rate B w (site h P z) (site h U z) = 0 := by
  let m := time (unit j.2)
  have l : Domain (value h P z) := k z
  have e := responseLaw k a z (direction (value h P z) w)
  unfold rate
  rw [show coords (site h U z) = _ from positionLaw k a z]
  rw [map_smul]
  change _ + form B (site h P z) (probe j.1 z • vary w (value h P z) (direction (value h P z) m)) = 0
  rw [map_smul,smul_eq_mul,vary,commute l b (timeSymm _)]
  exact e

end Gravity.ClockTranslation
