module
public import Gravity.TorusMaterial
public import Gravity.TorusPrincipal

/-! Construct the principal system from the tetrad and the coupling.
The two mixed blocks need not be equal. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusCharacteristics
open TorusMaterial TorusCoordinates TorusMultiplication TorusFrame
open TorusModes TorusWave TorusGraph TorusPrincipal SpatialEnergy
open TorusParseval (Torus)

variable (c : Chart) (B : ℝ)

def K := matrix c B (column c 0) (column c 0)
def C (i : Axis) := matrix c B (column c 0) (column c i.succ)
def E (i : Axis) := matrix c B (column c i.succ) (column c 0)
def F (i j : Axis) := matrix c B (column c i.succ) (column c j.succ)

def N := scalar (lapseField c)
def β (i : Axis) := scalar (shiftField c i)
def q (i j : Axis) := scalar (spatialField c i j)
def speedSq (i j : Axis) := β c i * β c j - N c * (N c * q c i j)

theorem mixed (i : Axis) :
    E c B i + C c B i = -(K c B * β c i + K c B * β c i) := by
  apply ContinuousMap.ext
  intro z
  apply ContinuousLinearMap.ext
  intro u
  funext l
  let e := c.e z
  let a := (frame e).symmetric u
  let b := (frame e).symmetric (Pi.basisFun ℝ (Fin 11) l)
  have h := HarmonicCone.timeSpace B |e.R.det| (c.timelike z) (column c i.succ z) a b
  change E c B i z u l + C c B i z u l =
    -((K c B z (shiftField c i z • u)) l + (K c B z (shiftField c i z • u)) l)
  rw [map_smul,Pi.smul_apply,smul_eq_mul]
  change C c B i z u l + E c B i z u l = -2 * shiftField c i z * K c B z u l at h
  linear_combination h

theorem speedValue (i j : Axis) (z : Torus) (u : Components) :
    speedSq c i j z u =
      (shiftField c i z * shiftField c j z - lapseField c z ^ 2 * spatialField c i j z) • u := by
  change shiftField c i z • shiftField c j z • u -
    lapseField c z • lapseField c z • spatialField c i j z • u = _
  rw [sub_smul,sq,smul_smul,smul_smul,smul_smul,mul_assoc]

theorem speedSym (i j : Axis) : speedSq c i j = speedSq c j i := by
  apply ContinuousMap.ext
  intro z
  apply ContinuousLinearMap.ext
  intro u
  rw [speedValue,speedValue,spatialSym c i j,mul_comm (shiftField c i z)]

theorem spatial (i j : Axis) :
    F c B i j + F c B j i = K c B * speedSq c i j + K c B * speedSq c j i := by
  rw [speedSym c j i]
  apply ContinuousMap.ext
  intro z
  apply ContinuousLinearMap.ext
  intro u
  funext l
  let e := c.e z
  let a := (frame e).symmetric u
  let b := (frame e).symmetric (Pi.basisFun ℝ (Fin 11) l)
  have h := HarmonicCone.spaceSpace B |e.R.det| (c.timelike z)
    (column c i.succ z) (column c j.succ z) a b
  change F c B i j z u l + F c B j i z u l = 2 *
    (shiftField c i z * shiftField c j z - lapseField c z ^ 2 * spatialField c i j z) *
      K c B z u l at h
  change F c B i j z u l + F c B j i z u l =
    K c B z (speedSq c i j z u) l + K c B z (speedSq c i j z u) l
  rw [speedValue,map_smul,Pi.smul_apply,smul_eq_mul,h]
  ring

theorem timeInvertible : (operator (N c)).IsInvertible := by
  have h (z : Torus) : lapseField c z ≠ 0 := (HarmonicCone.lapsePos (c.timelike z)).ne'
  let r : C(Torus,ℝ) := ⟨fun z => (lapseField c z)⁻¹,(lapseField c).continuous.inv₀ h⟩
  apply TorusMultiplication.invertible (B := scalar r)
  · intro z u
    exact inv_smul_smul₀ (h z) u
  · intro z u
    exact smul_inv_smul₀ (h z) u

theorem product (a b : MatrixField) : operator (a*b) = (operator a).comp (operator b) :=
  (compose (fun _ _ => rfl)).symm


variable {B} (hB : B ≠ 0)

def system (h : B ≠ 0) : Blocks where
  D := {
    lapse := operator (N c)
    kinetic := operator (K c B)
    cross := ∑ i, ((operator (K c B)).comp (operator (β c i)) + operator (C c B i)).comp (slot (d i))
    time := timeInvertible c
    hessian := mass c h }
  shift i := operator (β c i)
  q i j := operator (q c i j)
  timeSpace i := operator (C c B i)
  spaceTime i := operator (E c B i)
  spatial i j := operator (F c B i j)

theorem cone : Cone (system c hB) := by
  constructor
  · intro i v
    exact commute (lapseField c) (β c i) v
  · intro x _ _
    change (∑ i, ((operator (K c B)).comp (operator (β c i)) + operator (C c B i)).comp
      (slot (d i))) x = _
    rw [FunLike.coe_sum,Finset.sum_apply]
    rfl
  · intro i v
    have h := congrArg operator (mixed c B i)
    rw [map_add,map_neg,map_add,product] at h
    exact DFunLike.congr_fun h v
  · intro i j u
    have h := congrArg operator (spatial c B i j)
    simp only [speedSq,map_add,map_sub,product] at h
    exact DFunLike.congr_fun h u

end Gravity.TorusCharacteristics
