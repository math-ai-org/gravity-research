module
public import Gravity.ClockSourceFunctional

/-! Smooth multiplication operators for the columns of the local jet
differential along an unfiltered orbit. -/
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

def coefficient (i : Outer) (a : Slot) (F : Jet → ℝ) (y : Jet) :=
  column 0 (entry (fderiv ℝ F y) i a)

def fieldAt (i : Outer) (a : Slot) (F : Jet → ℝ) (x : Phase) : MatrixField :=
  compose (coefficient i a F) (jet h x)

theorem smoothCoeff (i : Outer) (a : Slot) {y : Jet} (d : ContDiffAt ℝ ∞ F y) :
    ContDiffAt ℝ ∞ (coefficient i a F) y := by
  refine (column 0).contDiff.contDiffAt.comp y (contDiffAt_pi.mpr fun j => ?_)
  exact (d.fderiv_right (by simp)).clm_apply contDiffAt_const

theorem coefficientValue (d : ∀ z, ContDiffAt ℝ ∞ F (jet h x z))
    (i : Outer) (a : Slot) (z : Torus) (u : Components) (j : Component) :
    fieldAt h i a F x z u j = u 0 * entry (row h F x z) i a j := by
  rw [fieldAt,TorusComposition.value (fun z => (smoothCoeff i a (d z)).continuousAt)]
  rfl

def shifted (U : ℝ → Phase) (p : ℝ × Patch) : Phase :=
  WithLp.toLp 2 (rotate p.2 (U p.1).fst,rotate p.2 (U p.1).snd)

theorem shiftJet (U : ℝ → Phase) (p : ℝ × Patch) (z : Torus) :
    jet h (shifted U p) z = jet h (U p.1) (z + displacement p.2) := by
  have e (a : Slot) : lift (shifted U p) a = rotate p.2 (lift (U p.1) a) := by
    rcases a with (_|_|i)
    · rfl
    · exact (TorusProduct.rotateLower _ _ _).symm
    · exact (TorusRegularPath.rotateGradient _ _ _).symm
  have k (w : Phase) (a : Slot) : TorusLocal.extract a (ClockLocal.args w) = lift w a := by
    rcases a with (_|_|i) <;> rfl
  funext i a
  cases i with
  | none =>
    change realize (TorusCoefficients.order h) (TorusLocal.extract a (ClockLocal.args _)) z =
      realize (TorusCoefficients.order h) (TorusLocal.extract a (ClockLocal.args _)) _
    rw [k,k,e,TorusProduct.shiftRealize]
  | some i =>
    have hs : 3 ≤ s-1 := by omega
    change realize hs (gradient i (TorusLocal.extract a (ClockLocal.args _))) z =
      realize hs (gradient i (TorusLocal.extract a (ClockLocal.args _))) _
    rw [k,k,e,← TorusRegularPath.rotateGradient,TorusProduct.shiftRealize]

structure Background (h : 6 ≤ s) (I : Set ℝ) (U : ℝ → Phase) (F : Jet → ℝ) : Prop where
  position : Smooth I (fun t => (U t).fst)
  momentum : Smooth I (fun t => (U t).snd)
  density : ∀ t ∈ I, ∀ᶠ r in 𝓝 t, ∀ z, ContDiffAt ℝ ∞ F (jet h (U r) z)

theorem smoothField (bg : Background h I U F) (i : Outer) (a : Slot) :
    TorusOrbit.Smooth I (fun t => operator (fieldAt h i a F (U t))) ∞ := by
  apply TorusOrbit.multiplier
  intro t ht
  have sm : ContDiffAt ℝ ∞ (shifted U) (t,0) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ H H).symm.toContinuousLinearMap.contDiff.contDiffAt.comp _
      ((bg.position t ht).prodMk (bg.momentum t ht))
  have d (z : Torus) := smoothCoeff i a ((bg.density t ht).self_of_nhds z)
  have atZero : shifted U (t,0) = U t := by
    simp [shifted,TorusShift.rotateZero]
    rfl
  have q := (jet h).contDiff.contDiffAt.comp _ sm
  have v : ∀ z, ContDiffAt ℝ ∞ (coefficient i a F) (jet h (shifted U (t,0)) z) :=
    by rw [atZero]; exact d
  apply ((TorusComposition.smooth v).comp (t,0) q).congr_of_eventuallyEq
  filter_upwards [(show ContinuousAt Prod.fst (t,(0:Patch)) from continuousAt_fst) (bg.density t ht)] with p hp
  apply ContinuousMap.ext
  intro z
  have good (u : Torus) : ContinuousAt (coefficient i a F) (jet h (shifted U p) u) := by
    rw [shiftJet]
    exact (smoothCoeff i a (hp _)).continuousAt
  change fieldAt h i a F (U p.1) (z + displacement p.2) =
    compose (coefficient i a F) (jet h (shifted U p)) z
  rw [fieldAt,TorusComposition.value (fun u => (smoothCoeff i a (hp u)).continuousAt),
    TorusComposition.value good,shiftJet]
end Gravity.ClockSource
