module
public import Gravity.ClockSourceCoefficient

/-! The physical source is a smooth family of bounded linear operators
from H^(2p+2) to E^(2p). The norm is independent of the probe frequency. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockSource
open TorusModes TorusParseval TorusFrame TorusContinuous UnitAddTorus
open ClockProbe (probe)
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff ComplexConjugate
variable {s n : ℕ} {T : Slab} {t : ℝ}
open TorusGradient (gradient)
open TorusGraph (Slot lift)
open TorusTail (smoother)
open ClockLocal (Jet jet)
open TorusCoefficients (average)
open TorusComposition (compose)
variable (h : 6 ≤ s) {F : Jet → ℝ} {x : Phase}
open TorusMultiplication (MatrixField operator action)
open TorusRegularPath (Smooth orbit)
open TorusShift (displacement)
open TorusTranslation (rotate)
open TorusEncoding (column)
open TorusBessel (lifted)
open SpatialEnergy (Op)
open ScalarLocalization (Patch)
variable {I : Set ℝ} {U : ℝ → Phase}

def matrices (p : ℕ) (F : Jet → ℝ) (x : Phase) (i : Outer) (a : Slot) :=
  lifted (p+1) (operator (fieldAt h i a F x))

def transfer (p : ℕ) (F : Jet → ℝ) (x : Phase) : H →L[ℝ] Phase :=
  combine.comp (ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi (matrices h p F x i))

def vector (p : ℕ) (F : Jet → ℝ) (x : Phase) (k : K) :=
  transfer h p F x (mode (2*p+2) k)

theorem represented (bg : Background h I U F) (ht : t ∈ I) (p : ℕ) (k : K) :
    Represents h (2*p) (U t) k F
      (fun i a => matrices h p F (U t) i a (mode (2*p+2) k)) := by
  intro i a
  have l := TorusBessel.conjugation (smoothField h bg i a) ht (p+1) (mode (2*p+2) k)
  rw [show 2*(p+1) = 2*p+2 by omega] at l
  filter_upwards [action (fieldAt h i a F (U t)) (lower (2*p+2) (mode (2*p+2) k)),
    realized (2*p+2) k] with z hz y
  intro j
  unfold matrices
  rw [l,hz,coefficientValue h (bg.density t ht).self_of_nhds,y]
  simp

theorem generates (bg : Background h I U F) (ht : t ∈ I) (p : ℕ) (k : K) (w : Phase) :
    symplectic 0 (smoother (2*p) (vector h p F (U t) k)) (smoother s w) =
      fderiv ℝ (reading h k F) (U t) w :=
  pairing h (bg.density t ht).self_of_nhds (represented h bg ht p k) w

theorem smoothPi {α E : Type} [Fintype α] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → α → H →L[ℝ] E} (hf : ∀ i, ContDiffAt ℝ ∞ (fun t => f t i) t) :
    ContDiffAt ℝ ∞ (fun r => ContinuousLinearMap.pi (f r)) t := by
  let L := ContinuousLinearMap.piEquivL ℝ H (fun _ : α => E)
  exact L.contDiff.contDiffAt.comp t (contDiffAt_pi.mpr hf)

theorem smoothTransfer (bg : Background h I U F) (ht : t ∈ I) (p : ℕ) :
    ContDiffAt ℝ ∞ (fun r => transfer h p F (U r)) t := by
  apply ContDiffAt.clm_comp contDiffAt_const
  apply smoothPi
  intro i
  apply smoothPi
  intro a
  exact (TorusBessel.smoothLifted (smoothField h bg i a) (p+1)).time ht

end Gravity.ClockSource
