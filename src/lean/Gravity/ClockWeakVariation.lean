module
public import Gravity.ClockVariationChart

/-! First variation of the weak Euler equation. No equation for the
perturbed nonlinear fields is assumed, even away from the endpoints. -/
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
open TorusRecovery (spacetime SplitField)
open TorusADMOpen (time drift)
open TorusADM (Split)
open TorusParseval (Torus)
open ClockADM (chartAt)
open scoped Matrix.Norms.Operator Matrix
open TorusEuler (variation)

theorem secondVariation {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {A : E → ℝ} (reg : ContDiffAt ℝ ∞ A x) (z w : E) :
    HasDerivAt (fun r : ℝ => fderiv ℝ A (x + r • z) w)
      (fderiv ℝ (fderiv ℝ A) x z w) 0 := by
  have e : HasDerivAt (fun r : ℝ => x + r • z) z 0 := affine x z
  have d : DifferentiableAt ℝ (fderiv ℝ A) ((fun r : ℝ => x + r • z) 0) := by
    simp only [zero_smul,add_zero]
    exact (reg.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have a := (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp_hasDerivAt 0
    (d.hasFDerivAt.comp_hasDerivAt 0 e)
  simpa only [zero_smul,add_zero] using! a

theorem Variation.spaceTest (p : Variation B h I X u) (nz : B ≠ 0) (ht : t ∈ I) (w : H) :
    HasDerivAt (fun r => variation B (order h) (vary h X u r) t (w,0))
      (positionVariation s (model B h) (lift B h X t) (u t) w) 0 := by
  let C := model B h
  let y := lift B h X t
  let z := ((u t).fst,change C y (u t))
  have d := TorusLegendre.smoothAction s C (interior_subset (p.regular nz ht)) (velocity C y)
  apply (secondVariation d z (w,0)).congr_of_eventuallyEq
  filter_upwards [p.charts ht] with r a
  obtain ⟨J,o,k,v,g⟩ := region a
  rw [← TorusEuler.firstVariation B h nz o v g k,p.lineState ht,p.lineSpeed nz ht]
  rfl

theorem Variation.timeTest (p : Variation B h I X u) (nz : B ≠ 0) (ht : t ∈ I) (w : H) :
    HasDerivAt (fun r => variation B (order h) (vary h X u r) t (0,lower 1 w))
      (pair s (u t).snd (lower 1 w)) 0 := by
  have d := (WithLp.sndL 2 ℝ H H).hasFDerivAt.comp_hasDerivAt 0 (p.differential nz ht)
  apply (((pair s).flip (lower 1 w)).hasFDerivAt.comp_hasDerivAt 0 d).congr_of_eventuallyEq
  filter_upwards [p.charts ht] with r a
  obtain ⟨J,o,k,v,g⟩ := region a
  exact TorusEuler.momentumPair B h nz o v g k _

theorem Variation.weak (p : Variation B h I X u) (nz : B ≠ 0) (ht : t ∈ I) (w : H) :
    HasDerivAt (fun a => deriv (fun r => variation B (order h) (vary h X u r) a (0,lower 1 w)) 0)
      (deriv (fun r => variation B (order h) (vary h X u r) t (w,0)) 0) t := by
  rw [(p.spaceTest nz ht w).deriv]
  exact (p.timeLaw nz ht w).congr_of_eventuallyEq (eventually_of_mem
    (p.opens.mem_nhds ht) fun _ ha => (p.timeTest nz ha w).deriv)

end Gravity.ClockSpatial
