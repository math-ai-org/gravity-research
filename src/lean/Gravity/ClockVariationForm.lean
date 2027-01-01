module
public import Gravity.ClockWeakVariation

/-! Smooth dependence of the local Euler covector on perturbation,
time and spatial translation together. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockSpatial
open TorusModes TorusTranslation TorusGenerator TorusGradient TorusRegularPath
open SpatialEnergy (Op)
open TorusWave (Axis)
open ScalarLocalization (Patch)
open Set Filter Topology
open scoped ContDiff
variable {r s : ℕ} {I : Set ℝ} {t : ℝ}
open TorusChain (position)
open TorusSpacetime (Field)
open TorusTail (smoother)
variable {u : ℝ → Phase} {X : Field}
open TorusLegendre (Coefficients chartRegion velocity)
open TorusSymbol (change positionVariation)
open TorusTaylor (hessian)
open TorusConcrete (model)
open TorusDynamical (lift)
open TorusCauchy (Data)
open TorusFromData (Evolution)
open TorusCoefficients (order)
open ClockApprox (RegularSeed)
variable {C : Coefficients} {T : Slab} {B a : ℝ} {D : Data} {n : ℕ}
  {profile : TorusScheme.Profile} [TorusScheme.Coding profile]

open TorusSpacetime (state speed shifted)
open TorusMomentumPath (canonical momentum)
variable {h : 6 ≤ s} {Z : Field}
open TorusParseval (Torus volume48 Component K)
open TorusFrame (Components)
open TorusSpacetime (jet)
open TorusFirstVariation (Family jets form base time space)
open TorusBlocks (put)
open TorusWave (d)
open TorusLocal (integrand)
open TorusTetrad (localFrame)
open TorusEuler (variation)
open ClockADM (chartAt)

theorem jetLine (x : TorusSpacetime.Smooth I X) (z : TorusSpacetime.Smooth I Z)
    (ht : t ∈ I) (r : ℝ) (y : Torus) :
    jet (line X Z r) t y = jet X t y + r • jet Z t y := by
  have l : fderiv ℝ (shifted (line X Z r)) (t,0) =
      fderiv ℝ (shifted X) (t,0) + r • fderiv ℝ (shifted Z) (t,0) :=
    (((x t ht).differentiableAt (by simp)).hasFDerivAt.add
      (((z t ht).differentiableAt (by simp)).hasFDerivAt.const_smul r)).fderiv
  funext a
  rcases a with (_|_|i)
  · rw [jet,l]; rfl
  · rfl
  rw [jet,l]; rfl

theorem joint (B : ℝ) (o : IsOpen I) (x : TorusSpacetime.Smooth I X)
    (c : TorusEuler.regular I X) (z : TorusSpacetime.Smooth I Z) (ht : t ∈ I) :
    ContDiffAt ℝ ∞ (fun p : ℝ × SpaceTime => form B (line X Z p.1) p.2) (0,t,0) := by
  let g := fun p : ℝ × SpaceTime => TorusFamilies.shifted (jets (line X Z p.1)) p.2
  have u : ContDiffAt ℝ ∞ g (0,t,0) := by
    have a := TorusFirstVariation.smoothJet o x t ht
    have b := TorusFirstVariation.smoothJet o z t ht
    have k : ContDiffAt ℝ ∞ (fun p : ℝ × SpaceTime =>
        TorusFamilies.shifted (jets X) p.2 + p.1 • TorusFamilies.shifted (jets Z) p.2) (0,t,0) :=
      (a.comp (f := Prod.snd) ((0:ℝ),t,0) contDiffAt_snd).add (contDiffAt_fst.smul (b.comp (f := Prod.snd) ((0:ℝ),t,0) contDiffAt_snd))
    apply k.congr_of_eventuallyEq
    filter_upwards [(show ContinuousAt (fun p : ℝ × SpaceTime => p.2.1) (0,t,0)
      by fun_prop) (o.mem_nhds ht)] with p hp
    exact ContinuousMap.ext fun _ => jetLine x z hp p.1 _
  have a (y : Torus) : ContDiffAt ℝ ∞ (fderiv ℝ (integrand B localFrame)) (g (0,t,0) y) := by
    simp only [g,origin,TorusFamilies.zero]
    exact TorusFirstVariation.smoothDensity B c ht y
  exact (TorusComposition.smooth a).comp _ u

theorem slice {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E → F} {x : E}
    (q : ContDiffAt ℝ ∞ (Function.uncurry f) (0,x)) (y : E) :
    ContDiffAt ℝ ∞ (fun r => fderiv ℝ (f r) x y) 0 :=
  (q.fderiv (g := fun _ => x) contDiffAt_const (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem Variation.forms (p : Variation B h I X u) (ht : t ∈ I) :
    ContDiffAt ℝ ∞ (fun r => base B (vary h X u r) t) 0 ∧
    ContDiffAt ℝ ∞ (fun r => time B (vary h X u r) t) 0 ∧
    ∀ i, ContDiffAt ℝ ∞ (fun r => space B (vary h X u r) t i) 0 := by
  let f := fun r => form B (vary h X u r)
  have q : ContDiffAt ℝ ∞ (Function.uncurry f) (0,t,0) :=
    joint B p.opens p.spacetime p.chart (smoothField _ p.opens p.smooth) ht
  exact ⟨q.comp (f := fun r => (r,t,0)) 0 (by fun_prop),slice q _,fun i => slice q _⟩

end Gravity.ClockSpatial
