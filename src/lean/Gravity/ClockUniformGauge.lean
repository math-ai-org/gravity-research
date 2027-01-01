module
public import Gravity.ClockJointCurvature

/-! The clock variation at a whole spatial slice is a smooth
continuous-field-valued function of time and translation. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockJoint
open HarmonicJets (Index)
open TorusParseval (Torus)
open TorusSpacetime (Field)
open TorusRegularPath (SpaceTime)
open TorusPartial TorusCoordinateField TorusRicci TorusJetDensity
open TorusBalance (gradient)
open TorusDensitized (entry)
open TorusBianchi (Region)
open TorusLocal (Point)
open ClockADM (chartAt)
open Set Filter Topology
open scoped Matrix.Norms.Operator Matrix ContDiff
variable {I : Set ℝ} {X Z : Field} {p : Event} {t : ℝ} {Y : ℝ → Field}
open TorusFirstVariation (jets smoothJet)
open TorusComposition (compose applyField)

def component (i : Index) (x : Point) := gauge x i

def signal (X Z : Field) (i : Index) (p : Event) :=
  fderiv ℝ (component i) (J X p) (J Z p)

theorem componentSmooth {x : Point} (d : good x) (i : Index) :
    ContDiffAt ℝ ∞ (component i) x :=
  contDiffAt_pi.mp (TorusJetSmooth.vector d) i

theorem measure (x : TorusSpacetime.Smooth I X) (z : TorusSpacetime.Smooth I Z)
    (c : TorusEuler.regular I X) (t : p.1 ∈ I) (i : Index) :
    HasDerivAt (fun r => TorusRicci.clock (ClockSpatial.line X Z r) i p)
      (signal X Z i p) 0 := by
  have d : good (J X p) := c _ t p.2
  have l := ((componentSmooth d i).differentiableAt (by simp)).hasFDerivAt
  have q := ClockSpatial.affine (J X p) (J Z p)
  apply (l.comp_hasDerivAt_of_eq 0 q (by simp)).congr_of_eventuallyEq
  filter_upwards with r
  change component i (TorusSpacetime.jet _ p.1 p.2) = _
  rw [ClockSpatial.jetLine x z t]
  rfl

theorem uniform (o : IsOpen I) (x : TorusSpacetime.Smooth I X) (z : TorusSpacetime.Smooth I Z)
    (c : TorusEuler.regular I X) (ht : t ∈ I) (i : Index) : TorusUniform.At (signal X Z i) t := by
  let w := TorusFamilies.shifted (jets X)
  let v := TorusFamilies.shifted (jets Z)
  let F := fderiv ℝ (component i)
  have a (y : SpaceTime) (k : y.1 ∈ I) (b : Torus) : ContDiffAt ℝ ∞ F (w y b) :=
    (componentSmooth (x := w y b) (c _ k _) i).fderiv_right (by simp)
  let g := compose F ∘ w
  have h : ContDiffAt ℝ ∞ g (t,0) :=
    (TorusComposition.smooth (a (t,0) ht)).comp _ (smoothJet o x t ht)
  let l := applyField (Ω := Torus) (E := Point) (F := ℝ)
  have lin : ContDiff ℝ ∞ l :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := C(Torus,Point →L[ℝ] ℝ))
      (F := C(Torus,Point) →L[ℝ] C(Torus,ℝ)) applyField
  have h₁ : ContDiffAt ℝ ∞ (fun y => l (g y)) (t,0) :=
    lin.contDiffAt.comp (t,0) h
  have h₂ : ContDiffAt ℝ ∞ v (t,0) := smoothJet o z t ht
  refine ⟨fun y => l (g y) (v y),h₁.clm_apply h₂,?_⟩
  filter_upwards [(show ContinuousAt Prod.fst ((t,0):SpaceTime) from continuousAt_fst)
    (o.mem_nhds ht)] with y hy
  intro b
  change compose F (w y) b (v y b) = _
  rw [TorusComposition.value (fun b => (a y hy b).continuousAt)]
  rfl

end Gravity.ClockJoint
