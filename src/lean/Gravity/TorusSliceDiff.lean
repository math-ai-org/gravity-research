module
public import Gravity.TorusRealizedGraph

/-! Directional calculus for the initial slice. Both the induced
metric and the three ambient connection matrices inherit regularity
from the smooth solution and the initial matching conditions. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusSliceDiff
open TorusCauchy TorusPartial TorusBianchi
open TorusInitialSlice (Starts metricValue)
open TorusADM (Spatial Shift normal)
open TorusCoordinates (Mat)
open TorusParseval (Torus)
open TorusSpacetime (Field)
open HarmonicJets (Index)
open scoped Matrix.Norms.Operator
open scoped Matrix

def move (z : Torus) (i : Fin 3) (r : ℝ) :=
  z + TorusShift.displacement (r • TorusGenerator.axis i)

theorem zero (z : Torus) (i : Fin 3) : move z i 0 = z := by
  simp [move,show TorusShift.displacement 0 = 0 from rfl]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
def Diff (f : Torus → E) := ∀ z i, DifferentiableAt ℝ (fun r => f (move z i r)) 0
theorem along {f : Torus → E} (a : Diff f) (z : Torus) (i : Fin 3) :
    HasDerivAt (fun r => f (move z i r)) (dx i f z) 0 := (a z i).hasDerivAt

structure Regular (D : Data) : Prop where
  metric : Diff (TorusCauchy.metric D)
  connection : ∀ i, Diff (TorusCauchy.connection D i)

variable {D : Data}

theorem regular {X : Field} {I : Set ℝ} (r : Starts D X) (s : Region I X)
    (t : (0:ℝ) ∈ I) : Regular D := by
  constructor
  · intro z i
    simp only [← metricValue r]
    exact (TorusPartial.along (TorusCoordinateField.metricSmooth s.h
      (p := (0,z)) t) i.succ).differentiableAt
  intro j z i
  simp only [← TorusInitialSlice.connection r s t]
  exact (TorusPartial.along (smoothA s (p := (0,z)) t j.succ) i.succ).differentiableAt

variable (a : Regular D)
include a

theorem shift (z : Torus) (i : Fin 3) :
    HasDerivAt (fun r => D.β (move z i r))
      (fderiv ℝ TorusCotangent.shift (metric D z) (dx i (metric D) z)) 0 := by
  have e := ((TorusTranslationForm.smoothShift
    (G := metric D z) (D.positive z).isUnit).differentiableAt (by simp)).hasFDerivAt
      |>.comp_hasDerivAt_of_eq 0 (along a.metric z i) (by rw [zero])
  simpa only [Function.comp_def,TorusCotangent.readShift (split D _)] using! e

theorem beta (z : Torus) (i j : Fin 3) :
    HasDerivAt (fun r => D.β (move z i r) j)
      (dx i (fun y => D.β y j) z) 0 :=
  ((ContinuousLinearMap.proj j : Shift →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0
    (shift a z i)).differentiableAt.hasDerivAt

theorem entry (z : Torus) (i : Fin 3) (j k : Index) :
    HasDerivAt (fun r => metric D (move z i r) j k) (dx i (metric D) z j k) 0 :=
  (TorusDensitized.entry j k).hasFDerivAt.comp_hasDerivAt 0 (along a.metric z i)

theorem dq (z : Torus) (i j k : Fin 3) :
    dx i (fun y => D.q y j k) z = dx i (metric D) z j.succ k.succ :=
  (entry a z i j.succ k.succ).deriv

theorem timeSpace (z : Torus) (i j : Fin 3) :
    dx i (metric D) z j.succ 0 =
      ∑ k, (dx i (fun y => D.q y j k) z * D.β z k +
        D.q z j k * dx i (fun y => D.β y k) z) := by
  have e := HasDerivAt.fun_sum (u := Finset.univ) fun (k : Fin 3) _ =>
    (entry a z i j.succ k.succ).fun_mul (beta a z i k)
  have w : (fun r => metric D (move z i r) j.succ 0) = fun r =>
      ∑ k : Fin 3, metric D (move z i r) j.succ k.succ * D.β (move z i r) k := rfl
  have b := entry a z i j.succ 0
  rw [w] at b
  have h := b.unique e
  rw [h]
  simp only [zero,dq a]
  rfl


omit a in
theorem direction (D : Data) (z : Torus) (i : Fin 3) :
    first D z i.succ = dx i (metric D) z := by
  rw [first,TorusGaugeData.spatial,trial,Fin.cons_succ]

theorem symmetric (z : Torus) : TorusConnection.Sym (first D z) := by
  intro i
  cases i using Fin.cases with
  | zero => exact speedSym D z
  | succ i =>
    rw [direction D]
    intro j k
    exact (entry a z i j k).unique ((entry a z i k j).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => symmetry D _ j k))

theorem inverse (z : Torus) (i : Fin 3) :
    HasDerivAt (fun r => (metric D (move z i r))⁻¹ 0 0)
      (2 * (connection D i z *ᵥ normal (D.β z)) 0 / (D.N z)^2) 0 := by
  let G := metric D z
  let M := connection D i z
  have s := symmetry D z
  have u := TorusADM.invertible (split D z) s
  have b := ((TorusDensitized.smoothInv u).differentiableAt (by simp)).hasFDerivAt
    |>.comp_hasDerivAt_of_eq 0 (along a.metric z i) (by rw [zero])
  have c := (TorusDensitized.entry 0 0).hasFDerivAt.comp_hasDerivAt 0 b
  have d : dx i (metric D) z = G * M + Mᵀ * G :=
    (direction D z i).symm.trans (TorusConnection.compatible u s (symmetric a z) _)
  have e : (G⁻¹ * (G * M + Mᵀ * G) * G⁻¹) =
      M * G⁻¹ + G⁻¹ * Mᵀ := by
    rw [mul_add,add_mul,← mul_assoc,Matrix.nonsing_inv_mul _ u,one_mul]
    simp only [Matrix.mul_assoc,Matrix.mul_nonsing_inv G (show IsUnit G.det from u),Matrix.mul_one]
  have l : (G⁻¹ * Mᵀ) 0 0 = (M * G⁻¹) 0 0 := by
    rw [Matrix.mul_apply,Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => by
      rw [Matrix.transpose_apply,TorusADM.inverseSym (split D z) s 0 k,mul_comm]
  have r : (M * G⁻¹) 0 0 = -(M *ᵥ normal (D.β z)) 0 / (D.N z)^2 := by
    simp only [Matrix.mul_apply,Matrix.mulVec,dotProduct,← Finset.sum_neg_distrib,
      Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by
      rw [TorusADM.inverseSym (split D z) s k 0,TorusADM.inverseTime (split D z) s]
      ring
  convert c using 1
  · rfl
  change 2 * (M *ᵥ normal (D.β z)) 0 / _ =
    (fderiv ℝ (fun Y : Mat => Y⁻¹) G (dx i (metric D) z)) 0 0
  rw [TorusDensitized.inverseDerivative u,d,e,Matrix.neg_apply,Matrix.add_apply,l,r]
  ring


theorem lapse (z : Torus) (i : Fin 3) :
    HasDerivAt (fun r => D.N (move z i r))
      (D.N z * (connection D i z *ᵥ normal (D.β z)) 0) 0 := by
  have p := D.lapse z
  have e (y : Torus) : -(metric D y)⁻¹ 0 0 = ((D.N y)^2)⁻¹ := by
    rw [TorusADM.inverseTime (split D y) (symmetry D y) 0,show normal (D.β y) 0 = 1 from rfl]
    ring
  have m : -(metric D (move z i 0))⁻¹ 0 0 ≠ 0 := by rw [zero,e]; positivity
  have t := ((inverse a z i).neg.inv m).sqrt (inv_ne_zero m)
  have u (y : Torus) := Real.sqrt_sq (D.lapse y).le
  simp only [Pi.inv_apply,Pi.neg_apply,zero,e,inv_inv,u] at t
  convert t using 1
  field_simp

theorem rate (z : Torus) (i k : Fin 3) :
    dx i (fun y => D.β y k) z =
      (connection D i z *ᵥ normal (D.β z)) k.succ +
      D.β z k * (connection D i z *ᵥ normal (D.β z)) 0 -
      (D.N z)^2 * ∑ j : Fin 3, (D.q z)⁻¹ k j * connection D i z 0 j.succ := by
  have b := (ContinuousLinearMap.proj k : Shift →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0
    (shift a z i)
  refine ((beta a z i k).unique b).trans ?_
  change fderiv ℝ TorusCotangent.shift (metric D z) (dx i (metric D) z) k = _
  rw [← direction D]
  exact TorusShiftRate.derivative (split D z) (symmetry D z) (symmetric a z) _ _

end Gravity.TorusSliceDiff
