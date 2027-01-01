module
public import Gravity.ClockFourierTest
public import Gravity.ClockLambda

/-! Local reconstruction of the four components of the gauge variation
from the normalized clock pulse responses. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockProbe
open TorusParseval (K Torus volume48)
open TorusModes
open HarmonicJets (Vec Index)
open MeasureTheory Filter Set Topology
open scoped Matrix.Norms.Operator Matrix
open TorusPartial TorusCoordinateField
open TorusCauchyLimit (coupling)
open TorusSpacetime (Field)
open TorusFromData (Evolution)
open TorusCauchy (Data)
open TorusRecovery (spacetime)
open ClockADM (row along multiplier)
variable {g B s t : ℝ} {D : Data} {T : Slab} {X : Field}
  {Y : ℝ → Field} {u : Index → Event → ℝ}

def density (B : ℝ) (M : TorusCoordinates.Mat) (v : Vec) : Vec →ₗ[ℝ] ℝ where
  toFun := multiplier B M v
  map_add' a b := by
    have h : row M (a+b) = row M a + row M b := by
      funext i
      cases i using Fin.cases <;> simp [row,ClockADM.along] <;> ring
    simp only [ClockADM.multiplier,h,add_dotProduct,mul_add]
  map_smul' r a := by
    have h : row M (r • a) = r • row M a := by
      funext i
      cases i using Fin.cases <;> simp [row,ClockADM.along] <;> ring
    simp only [ClockADM.multiplier,h,smul_dotProduct,smul_eq_mul,RingHom.id_apply]
    ring

def response (B : ℝ) (X : Field) (u : Index → Event → ℝ) (t : ℝ)
    (j : K × Index) :=
  ∫ z, multiplier B (spacetime X t z) (fun i => u i (t,z)) (test j z) ∂volume48

theorem reconstruct (a : ClockADM.chartAt X t) (nz : B ≠ 0)
    (sm : ∀ i, TorusUniform.At (u i) t)
    (e : ∀ j, response B X u t j = 0) : ∀ z i, u i (t,z) = 0 := by
  obtain ⟨_,_,ht,_,s⟩ := a
  let L (z : Torus) := density B (spacetime X t z) (fun i => u i (t,z))
  have cont (v : Vec) : Continuous (fun z => L z v) := by
    have k : Continuous (spacetime X t) :=
      continuous_const.add (TorusJetDensity.unpack.continuous.comp (X t).continuous)
    apply continuous_iff_continuousAt.mpr
    intro z
    have b := s t ht z
    have c := (ClockADM.smoothRow b v).continuousAt.comp (k.continuousAt (x := z))
    have d := (TorusDensitized.smooth (TorusCotangent.negative b
      (TorusTetrad.symmetry _))).continuousAt.comp (k.continuousAt (x := z))
    refine (continuousAt_const.mul ((TorusDensitized.entry 0 0).continuous.continuousAt.comp d)).mul ?_
    change ContinuousAt (fun w => row (spacetime X t w) v ⬝ᵥ (fun i => u i (t,w))) z
    unfold ContinuousAt dotProduct
    apply tendsto_finsetSum
    exact fun i _ => (continuousAt_pi.mp c i).mul (TorusIntegral.continuous (sm i)).continuousAt
  have zero (i : Index) : ∀ z, L z (Pi.single i 1) = 0 := by
    apply separate (cont _)
    intro k
    have h : (∫ z, L z (test (k,i) z) ∂volume48) = 0 := e (k,i)
    simpa only [test,map_smul,smul_eq_mul] using h
  intro z i
  have f : ∀ v, L z v = 0 := by
    intro v
    have q : ∑ i : Index, v i • (Pi.single i 1 : Vec) = v := by
      funext j
      simp [Finset.sum_apply,Pi.single_apply]
    rw [← q,map_sum]
    simp [zero]
  exact congrFun ((ClockADM.nondegenerate (s t ht z) (TorusTetrad.symmetry _) nz
    (fun i => u i (t,z))).mp f) i

end Gravity.ClockProbe
