module
public import Gravity.ClockTranslationFlux

/-! The translated momentum gives exactly the phase symplectic form,
including the sign convention and the one-order shift of position. -/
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

theorem finite {f : Torus → ℝ} (c : Continuous f) : Integrable f volume48 :=
  TorusCoefficients.integrable ⟨_,c⟩

theorem deltaCont {V : Torus → Components} (k : valid (order h) P) (B : ℝ) (U : Phase) (l : Continuous V) :
    Continuous (fun z => delta B (site h P z) (site h U z) (V z)) := by
  have a (z) : Domain (value h P z) := k z
  have b : Continuous (fun z => site h U z none) :=
    (continuous_apply _).comp (site h U).continuous
  unfold delta
  exact (b.dotProduct l).sub (continuous_finsetSum _ fun i _ =>
    changeCont (cont h P) a B i (cont h U) l continuous_const (contSlope h P i) (contSlope h U i))

theorem work (h : 6 ≤ s) (U W : Phase) :
    TorusModes.pair 0 (lower s W.snd) (lower 1 (lower s U.fst)) =
      ∫ z, site h W z none ⬝ᵥ value h U z ∂volume48 := by
  change ⟪lower (2*0) (lower s W.snd),lower 1 (lower s U.fst)⟫ = _
  rw [mul_zero,lowerZero,(TorusSynthesis.inner _ _).2]
  apply integral_congr_ae
  filter_upwards [TorusLocal.sampleValue (order h) (ClockLocal.args W) none,
    TorusLocal.sampleValue (order h) (ClockLocal.args U) (some none)] with z a b
  change site h W z none = TorusFrame.read s W.snd z at a
  change value h U z = TorusFrame.read s (lower 1 U.fst) z at b
  rw [a,b,asZero s,asZero s,add 1 s,add s 1,add_comm 1 s]
  rfl

theorem canonical (k : valid (order h) P) (B : ℝ) (U W : Phase) :
    symplectic 0 (smoother s U) (smoother s W) =
      (∫ z, delta B (site h P z) (site h W z) (value h U z) ∂volume48) -
      ∫ z, delta B (site h P z) (site h U z) (value h W z) ∂volume48 := by
  have c (X Y : Phase) : Integrable (fun z => site h X z none ⬝ᵥ value h Y z) volume48 :=
    finite (((continuous_apply none).comp (site h X).continuous).dotProduct (cont h Y))
  have r : (∫ z, ∑ i, flux h B P W U i z ∂volume48) = 0 := by
    rw [integral_finsetSum _ (fun i _ => finite (boundary k B W U i).1)]
    exact Finset.sum_eq_zero fun i _ => (boundary k B W U i).2
  change TorusModes.pair 0 (lower s W.snd) (lower 1 (lower s U.fst)) -
    TorusModes.pair 0 (lower s U.snd) (lower 1 (lower s W.fst)) = _
  rw [work h,work h,← integral_sub (c W U) (c U W),
    ← integral_sub (finite (deltaCont k B W (cont h U))) (finite (deltaCont k B U (cont h W)))]
  refine (sub_zero _).symm.trans ((congrArg (_ - ·) r.symm).trans ?_)
  refine (integral_sub ((c W U).sub (c U W))
    (integrable_finsetSum Finset.univ fun i _ => finite (boundary k B W U i).1)).symm.trans ?_
  exact integral_congr_ae (Eventually.of_forall fun z =>
    (exchange (p := site h P z) (k z) B (site h W z) (site h U z)).symm)

end Gravity.ClockTranslation
