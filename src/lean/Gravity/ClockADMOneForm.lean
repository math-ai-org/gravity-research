module
public import Gravity.ClockADMRates

/-! The clock readout and the spatial momentum use a single
canonical translation, including both first-derivative offsets. -/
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

theorem clock (k : Domain (coords p)) (B : ℝ) (f : Vec) :
    translated B p (direction (coords p) (time f)) = ClockLocal.clock B f p := by
  rw [translated,ClockLocal.clock,ClockADM.reading]
  congr 1
  · rw [clockDirection k]; rfl
  rw [ClockADM.offset,TorusCotangent.div]
  rw [mul_add,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [wedge,densityClock k,driftCoordinate k i (timeSymm f),densityDerivative k,driftDerivative k]
  change B * (-H (base p) 0 0 * (f 0 / lapse (base p))) *
    fderiv ℝ shift (base p) (ClockLocal.grad p i) i -
    B * fderiv ℝ H (base p) (ClockLocal.grad p i) 0 0 * f i.succ = _
  ring

theorem spatialMomentum (k : Domain (coords p)) (B : ℝ) {Y : Spatial} (y : Y.IsSymm) :
    translated B p (direction (coords p) (spaceStep Y)) =
      TorusTranslationForm.translated B (base p) (ClockLocal.grad p) (p none) Y := by
  have e (i : Axis) : D (drift i) (coords p) (direction (coords p) (spaceStep Y)) = 0 :=
    driftCoordinate k i (w := spaceStep Y) y
  simp only [translated,wedge,e,mul_zero,sub_zero,← Finset.mul_sum]
  simp only [spaceDirection _ y,
    densityDerivative k,TorusPhysicalMomentum.inverseEncode (spatialSym y _),driftDerivative k]
  rfl

theorem spatialComponent (k : Domain (coords p)) (B : ℝ) (i : Fin 6) :
    translated B p (direction (coords p) (spaceStep (GraphSites.sym (Pi.single i 1)))) =
      ClockLocal.pi B p i :=
  spatialMomentum k B (GraphSites.symmetric _)

theorem invisible : unpack (Pi.single 10 1) = 0 := by
  ext i j
  change (TorusCoordinates.raw (Pi.single 10 1)).1 i j = 0
  fin_cases i <;> fin_cases j <;>
    simp [TorusCoordinates.raw,TorusCoordinates.order,Pi.single_apply]

theorem scalar (k : Domain (coords p)) (B : ℝ) :
    translated B p (Pi.single 10 1) = p none 10 := by
  simp [translated,wedge,densityDerivative k,driftDerivative k,invisible]

end Gravity.ClockTranslation
