module
public import Gravity.ClockADMDirections

/-! The derivatives of the density and shift in ADM coordinates. -/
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

theorem metricDerivative (q v : Components) :
    HasDerivAt (fun r : ℝ => metric (q+r • v)) (unpack v) 0 := by
  have d := (unpack.hasFDerivAt.comp_hasDerivAt 0 (ClockSpatial.affine q v)).const_add TorusBasis.flat
  exact d

theorem densityDerivative (k : Domain q) (B : ℝ) (v : Components) :
    D (density B) q v = B * fderiv ℝ H (metric q) (unpack v) 0 0 := by
  have l := ((smoothDensity k B).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 (ClockSpatial.affine q v) (by simp)
  obtain ⟨_,_,a⟩ := k
  have t := TorusDensitized.smooth (TorusCotangent.negative a (TorusTetrad.symmetry _))
  have d := (t.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 (metricDerivative q v) (by simp)
  exact l.unique (((entry 0 0).hasFDerivAt.comp_hasDerivAt 0 d).const_mul B)

theorem driftDerivative (k : Domain q) (i : Axis) (v : Components) :
    D (drift i) q v = fderiv ℝ shift (metric q) (unpack v) i := by
  have l := ((smoothDrift k i).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 (ClockSpatial.affine q v) (by simp)
  obtain ⟨_,_,a⟩ := k
  have d := ((smoothShift a.positive.isUnit).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 (metricDerivative q v) (by simp)
  exact l.unique (hasDerivAt_pi.mp d i)

theorem driftCoordinate (k : Domain q) (i : Axis) {w : Data} (l : w.1.IsSymm) :
    D (drift i) q (direction q w) = w.2.2 i := by
  have a := ((smoothDrift k i).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 (derivative q w) (start k w).symm
  have b : HasDerivAt (fun r : ℝ => (data q).2.2 i + r * w.2.2 i) (w.2.2 i) 0 := by
    simpa using! ((hasDerivAt_id' (0:ℝ)).mul_const (w.2.2 i)).const_add ((data q).2.2 i)
  exact a.unique (b.congr_of_eventuallyEq ((inverse k l).mono
    fun _ e => congrArg (fun t : Data => t.2.2 i) e))

theorem densityClock (k : Domain q) (B : ℝ) (f : Vec) :
    D (density B) q (direction q (time f)) =
      B * (-H (metric q) 0 0 * (f 0 / lapse (metric q))) := by
  rw [densityDerivative k,clockDirection k,
    TorusPhysicalMomentum.inverseEncode (ClockADM.verticalSym (TorusTetrad.symmetry _) _)]
  obtain ⟨N,β,a⟩ := k
  rw [ClockADM.timeColumn a (TorusTetrad.symmetry _) _ 0,row,ClockADM.along]
  simp only [Pi.add_apply,Pi.smul_apply,Fin.cons_zero,smul_eq_mul,TorusADM.normal,mul_one,add_zero]

end Gravity.ClockTranslation
