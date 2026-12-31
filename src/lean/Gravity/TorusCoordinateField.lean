module
public import Gravity.TorusPartial

/-! Interpret the jet in spacetime coordinates and differentiate
the metric-dependent test directions. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusCoordinateField
open TorusPartial TorusSpacetime TorusJetDensity TorusMetricVariation
open HarmonicJets (Index Vec)
open TorusFrame (Components)
open TorusCoordinates (Mat)
open TorusLocal (Point)
open scoped Matrix.Norms.Operator
open scoped Matrix ContDiff Topology

def field (X : Field) (p : Event) := X p.1 p.2
def J (X : Field) (p : Event) := jet X p.1 p.2
def G (X : Field) (p : Event) := base (J X p)
def scalar (X : Field) (p : Event) := field X p 10
def w (X : Field) (p : Event) := TorusCurrent.gradient (J X p)
def Γ (X : Field) (p : Event) := connection (J X p)
def C (X : Field) (p : Event) := gauge (J X p)
def M (X : Field) (p : Event) := metricDensity (J X p)
def direction (X : Field) (U : Mat) (p : Event) := D (J X p) U

variable {I : Set ℝ} {X : Field} {p : Event}

theorem fieldSmooth (h : Smooth I X) (t : p.1 ∈ I) : smooth (field X) p :=
  (ContinuousMap.evalCLM ℝ p.2 : TorusContinuous.Fields →L[ℝ] Components).contDiff.contDiffAt.comp _ (h _ t)

theorem jetSmooth (hi : IsOpen I) (h : Smooth I X) (t : p.1 ∈ I) : smooth (J X) p :=
  (ContinuousMap.evalCLM ℝ p.2 : TorusLocal.Fields →L[ℝ] Point).contDiff.contDiffAt.comp _
    (TorusFirstVariation.smoothJet hi h _ t)

theorem metricSmooth (h : Smooth I X) (t : p.1 ∈ I) : smooth (G X) p := by
  change ContDiffAt ℝ ∞ (fun u => TorusBasis.flat + unpack (field X (shift p u))) _
  exact contDiffAt_const.add ((unpack.contDiff.contDiffAt).comp _ (fieldSmooth h t))

theorem fieldDiff (h : Smooth I X) (t : p.1 ∈ I) (i : Index) :
    diff i (field X) p = J X p (TorusCurrent.slot i) := by
  have a := (ContinuousMap.evalCLM ℝ p.2).hasFDerivAt.comp (origin p)
    ((h _ t).differentiableAt (by simp)).hasFDerivAt
  refine (DFunLike.congr_fun a.fderiv (unit i)).trans ?_
  cases i using Fin.cases <;> rfl

theorem metricDiff (h : Smooth I X) (t : p.1 ∈ I) (i : Index) :
    diff i (G X) p = tangent (J X p) i := by
  have e : G X ∘ shift p = fun u => TorusBasis.flat + unpack (field X (shift p u)) := rfl
  rw [diff,e,fderiv_const_add]
  exact (TorusPartial.apply (fieldSmooth h t) unpack i).trans (congrArg unpack (fieldDiff h t i))

theorem scalarDiff (h : Smooth I X) (t : p.1 ∈ I) (i : Index) :
    diff i (scalar X) p = w X p i := by
  let L := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 11 => ℝ) 10
  exact (TorusPartial.apply (fieldSmooth h t) L i).trans (congrArg L (fieldDiff h t i))

theorem connection (h : Smooth I X) (t : p.1 ∈ I) :
    Γ X p = TorusConnection.gamma (G X p) (fun i => diff i (G X) p) := by
  simp only [metricDiff h t]; rfl

theorem densityDiff (h : Smooth I X) (t : p.1 ∈ I) (d : good (J X p)) (i : Index) :
    diff i (M X) p = rate (J X p) i := by
  have b := chain (metricSmooth h t)
    ((TorusDensitized.smooth (regular d)).differentiableAt (by simp)) i
  rw [metricDiff h t] at b
  exact b

theorem contracted (h : Smooth I X) (t : p.1 ∈ I) (d : good (J X p)) :
    C X p = TorusConnection.clock (M X p) (fun i => diff i (M X) p) := by
  simp only [densityDiff h t d]; rfl

theorem directionDiff (h : Smooth I X) (t : p.1 ∈ I) (d : good (J X p)) (U : Mat) (i : Index) :
    HasDerivAt (fun r => direction X U (line p i r))
      (DD (J X p) (tangent (J X p) i) U) (atTime p i) := by
  have b := along (metricSmooth h t) i
  rw [metricDiff h t] at b
  have a := (((TorusDensitized.smooth (regular d)).fderiv_right (m := ∞)
    (by simp)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq (atTime p i) b
      (by rw [initial]; rfl)
  have m := a.clm_apply (hasDerivAt_const (atTime p i) U)
  rw [map_zero,add_zero] at m
  exact m

end Gravity.TorusCoordinateField
