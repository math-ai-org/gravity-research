module
public import Gravity.ClockMovingTest
public import Gravity.ClockLinearized

/-! Off-shell metric identity. Inverting the differential of the
densitization uses its involution in dimension four. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockResidual
open HarmonicJets (Index Two)
open TorusPartial TorusSpacetime TorusJetDensity TorusJetCoefficients TorusMetricVariation
open TorusCoordinateField TorusDensitized TorusLocal TorusPalatini
open TorusCoordinates (Mat)
open TorusFirstVariation (localForm)
open TorusBlocks (put)
open TorusFrame (Components)
open TorusMetricFlux
open ClockSpatial (euler)
open ClockADM (chartAt)
open scoped Matrix.Norms.Operator
open scoped Matrix ContDiff Topology
variable {I : Set ℝ} {X : Field} {p : Event} {B κ : ℝ}

def pack : Mat →L[ℝ] Components :=
  LinearMap.toContinuousLinearMap (𝕜 := ℝ)
    { toFun := fun W => TorusCoordinates.pack (TorusCoordinates.entries W,0)
      map_add' := fun W U => by rw [← map_add]; simp only [Prod.mk_add_mk,add_zero]; rfl
      map_smul' := fun c W => by
        change _ = c • _
        rw [← map_smul]; simp only [Prod.smul_mk,smul_zero]; rfl }

def testAt (X : Field) (p : Event) (U : Mat) :=
  pack (fderiv ℝ H (H (G X p)) U)

theorem contract (a : chartAt X p.1) (B : ℝ) {U : Mat} (s : TorusPivot.Symmetric U) :
    euler B X p (testAt X p U) =
      (∑ k, pair U (variation B X p k)) - pair U (position B (J X p)) := by
  obtain ⟨I,o,t,h,g⟩ := ClockSpatial.region a
  have d : good (J X p) := g _ t p.2
  have n : (G X p).det < 0 := regular d
  let W := fderiv ℝ H (H (G X p)) U
  let v := testAt X p U
  have ws : TorusPivot.Symmetric W := TorusConnection.symDerivative ((det n).trans_lt n)
    (TorusConnection.symH (TorusTetrad.symmetry (J X p (some none)))) s
  have r : TorusCoordinates.raw v = (TorusCoordinates.entries W,0) :=
    TorusCoordinates.right ws
  have z : v 10 = 0 := congrArg Prod.snd r
  have u : unpack v = W := congrArg (fun y : HarmonicDensity.Value => Matrix.of y.1) r
  have b : D (J X p) (unpack v) = U := by rw [u]; exact onto n _
  have m : euler B X p v = (∑ k, deriv (input B X p k v) (atTime p k)) -
      localForm B X p.1 p.2 (put (some none) v) := by rw [Fin.sum_univ_succ]; rfl
  have e : localForm B X p.1 p.2 (put (some none) v) =
      pairing (position B (J X p)) (D (J X p) (unpack v)) +
        ∑ i, pairing (momentum B (J X p) i) (DD (J X p) (tangent (J X p) i) (unpack v)) :=
    undifferentiated d B z
  rw [m]
  simp only [fluxDiff B o h t d _ z,Finset.sum_add_distrib,e,b]
  rw [add_comm,add_sub_add_right_eq_sub]
  rfl

theorem metric (a : chartAt X p.1) (cal : 2*B*κ = 1) (i j : Index) :
    euler B X p (testAt X p (test i j)) = -(B * ClockWave.defect κ X i j p) := by
  have m := contract a B (symmetric i j)
  simp only [read,Finset.sum_add_distrib] at m
  obtain ⟨I,o,t,h,g⟩ := ClockSpatial.region a
  have d : good (J X p) := g _ t p.2
  have u := jetSmooth o h t
  have x := TorusReduced.residual B u d i j
  have y := TorusReduced.residual B u d j i
  rw [TorusRicci.symmetric o h t d j i] at y
  rw [ClockWave.reducedDefect cal]
  unfold TorusReduced.correction
  linear_combination m - x - y

end Gravity.ClockResidual
