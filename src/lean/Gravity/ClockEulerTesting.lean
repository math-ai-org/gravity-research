module
public import Gravity.ClockEulerExchange

/-! Test the varied Euler residual without differentiating the
integration-by-parts identity under the integral sign. -/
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
open TorusWeakForm (slot)
open TorusContinuous (Fields realize)

def functional (A : Family) (D : Axis → Family) (E : Family) (w : Fields) :=
  read (slot none w) E + ∑ i, read (slot (d i) w) (D i) - read (slot (some none) w) A

def balance (B : ℝ) (X : Field) (t : ℝ) :=
  functional (base B X t) (space B X t) (time B X t)

theorem boundary (hs : 3 ≤ s) (B : ℝ) (a : chartAt X t) (w : H) :
    balance B X t (position hs w) = read (slot none (position hs w)) (time B X t) -
      variation B hs X t (w,0) := by
  obtain ⟨J,o,e,v,k⟩ := region a
  have f := TorusFirstVariation.formSmooth B o v k e
  have l := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ =>
    eq_neg_of_add_eq_zero_left (TorusWeakForm.byParts hs B k e f w i)
  rw [Finset.sum_neg_distrib] at l
  rw [TorusWeakForm.variation hs B k e,TorusWeakForm.spaceTest,map_add,map_sum]
  unfold balance functional
  change _ + (∑ i, TorusWeakForm.pair (space B X t i) (slot (d i) (position hs w))) -
    TorusWeakForm.pair (base B X t) (slot (some none) (position hs w)) = _
  rw [l]
  abel

theorem Variation.integrated (p : Variation B h I X u) (nz : B ≠ 0) (ht : t ∈ I) (w : H) :
    HasDerivAt (fun r => balance B (vary h X u r) t (TorusChain.position (order h) w)) 0 0 := by
  let v := TorusChain.position (order h) w
  let g := fun y => deriv (fun r => tested B (vary h X u r) v y) 0
  have d : HasDerivAt g (positionVariation s (model B h) (lift B h X t) (u t) w) t := by
    apply (p.timeLaw nz ht w).congr_of_eventuallyEq
    filter_upwards [p.opens.mem_nhds ht] with y hy
    have eq : (fun r => tested B (vary h X u r) v y) =ᶠ[𝓝 (0:ℝ)]
        fun r => variation B (order h) (vary h X u r) y (0,lower 1 w) :=
      (p.charts hy).mono fun _ a => (testValue (order h) B a w).symm
    exact eq.deriv_eq.trans (p.timeTest nz hy w).deriv
  have a := (p.mixed ht v).sub (p.spaceTest nz ht w)
  rw [← d.deriv,sub_self] at a
  apply a.congr_of_eventuallyEq
  exact (p.charts ht).mono fun _ e => boundary (order h) B e w

end Gravity.ClockSpatial
