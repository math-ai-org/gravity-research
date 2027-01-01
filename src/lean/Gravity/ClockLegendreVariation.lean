module
public import Gravity.ClockAffineField

/-! The derivative of the reconstructed canonical momentum is fixed
by the velocity equation. Its time derivative is fixed by the other
half of the symplectic equation. -/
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

def vary (h : 6 ≤ s) (X : Field) (u : ℝ → Phase) := line X (field (order h) u)

theorem Variation.lineState (p : Variation B h I X u) (ht : t ∈ I) (r : ℝ) :
    state s (vary h X u r) t = (lift B h X t).fst + r • (u t).fst := by
  rw [vary,stateLine (order h) p.spacetime (smoothField _ p.opens p.smooth) ht,p.position ht]
  rfl

theorem Variation.lineSpeed (p : Variation B h I X u) (nz : B ≠ 0) (ht : t ∈ I) (r : ℝ) :
    TorusSpacetime.speed (state s (vary h X u r)) t = velocity (model B h) (lift B h X t) +
      r • change (model B h) (lift B h X t) (u t) := by
  rw [vary,speedLine (order h) p.opens p.spacetime (smoothField _ p.opens p.smooth) ht,p.speed nz ht]
  exact congrArg (· + _) (TorusMomentumPath.velocity h B nz
    (TorusEuler.inside h p.spacetime p.chart ht)).symm

theorem dproduct {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : E → E →L[ℝ] E} {M : E → E} {x z : ℝ → E} {v w : E}
    (k : DifferentiableAt ℝ K (x 0)) (m : DifferentiableAt ℝ M (x 0))
    (a : HasDerivAt x v 0) (b : HasDerivAt z w 0) :
    HasDerivAt (fun r => K (x r) (z r) + M (x r))
      (fderiv ℝ K (x 0) v (z 0) + K (x 0) w + fderiv ℝ M (x 0) v) 0 :=
  ((k.hasFDerivAt.comp_hasDerivAt 0 a).clm_apply b).add (m.hasFDerivAt.comp_hasDerivAt 0 a)

theorem product {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : E → E →L[ℝ] E} {M : E → E} {q : E} (k : DifferentiableAt ℝ K q)
    (m : DifferentiableAt ℝ M q) (v y w : E) :
    HasDerivAt (fun r : ℝ => K (q+r • y) (v+r • w) + M (q+r • y))
      (fderiv ℝ K q y v + K q w + fderiv ℝ M q y) 0 := by
  have dk : DifferentiableAt ℝ K (q + (0:ℝ) • y) := by rw [zero_smul,add_zero]; exact k
  have dm : DifferentiableAt ℝ M (q + (0:ℝ) • y) := by rw [zero_smul,add_zero]; exact m
  have e := dproduct (x := fun r => q+r • y) (z := fun r => v+r • w)
    dk dm (affine q y) (affine v w)
  simpa only [zero_smul,add_zero] using e

theorem momentumLaw {y : Phase} (k : y.fst ∈ chartRegion s C) (z : Phase) :
    HasDerivAt (fun r : ℝ => C.kinetic (y.fst + r • z.fst) (velocity C y + r • change C y z) +
      C.mixed (y.fst + r • z.fst)) z.snd 0 := by
  have a : TorusLegendre.admissible s C y.fst := interior_subset k
  have e := product (a.1.differentiableAt (by simp)) (a.2.1.differentiableAt (by simp))
    (velocity C y) z.fst (change C y z)
  have id : C.kinetic y.fst (change C y z) =
      z.snd - fderiv ℝ C.kinetic y.fst z.fst (velocity C y) - fderiv ℝ C.mixed y.fst z.fst :=
    (a.2.2.2.1.inverse_apply_eq.mp rfl).symm
  rw [id] at e
  exact e.congr_deriv (by abel)

theorem Variation.differential (p : Variation B h I X u) (nz : B ≠ 0) (ht : t ∈ I) :
    HasDerivAt (fun r => lift B h (vary h X u r) t) (u t) 0 := by
  let y := lift B h X t
  let C := model B h
  let z := u t
  let A := (WithLp.prodContinuousLinearEquiv 2 ℝ H H).symm.toContinuousLinearMap
  have e := A.hasFDerivAt.comp_hasDerivAt 0 ((affine y.fst z.fst).prodMk
    (momentumLaw (p.regular nz ht) z))
  apply e.congr_of_eventuallyEq
  exact Eventually.of_forall fun r => by
    change WithLp.toLp 2 (state s (vary h X u r) t,
      C.kinetic (state s (vary h X u r) t) (TorusSpacetime.speed (state s (vary h X u r)) t) +
      C.mixed (state s (vary h X u r) t)) = _
    rw [p.lineState ht,p.lineSpeed nz ht]
    rfl

theorem Variation.timeLaw (p : Variation B h I X u) (nz : B ≠ 0) (ht : t ∈ I) (w : H) :
    HasDerivAt (fun r => pair s (u r).snd (lower 1 w))
      (positionVariation s (model B h) (lift B h X t) (u t) w) t := by
  obtain ⟨v,d,e⟩ := p.equation t ht
  rw [← (split (p.regular nz ht) e).2]
  exact ((pair s).flip (lower 1 w)).hasFDerivAt.comp_hasDerivAt t
    ((WithLp.sndL 2 ℝ H H).hasFDerivAt.comp_hasDerivAt t d)
end Gravity.ClockSpatial
