module
public import Gravity.ClockPotentialContinuation
public import Gravity.ClockTrace

/-! An orthonormal basis for each positive spatial metric, with its
dual coframe. Existence uses the positive square root of the cometric. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff
open Jet (smooth adjoint partialGrad partialHess evaluate Triple Second)

namespace Potential
open Jet (Spatial firstJet secondJet hessianJet gradientJet)
namespace Normal
open Jet (Triple Quad)
variable {u : X} {p : Site}

structure Basis (u : X) where
  P : Matrix3
  Q : Matrix3
  pair : ∀ i j, ∑ k, P i k * P j k = upper u i j
  dual : ∀ i j, ∑ k, P i k * Q k j = if i = j then 1 else 0

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

theorem existsBasis (h : (metric u).PosDef) : Nonempty (Basis u) := by
  let A := (metric u)⁻¹
  let L := CFC.sqrt A
  have a : A.PosDef := h.inv
  have r : L * L = A := CFC.sqrt_mul_sqrt_self _ (nonneg_iff_posSemidef.mpr a.posSemidef)
  have e : L.IsHermitian := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  have s (i j : I) : L i j = L j i := by simpa using e.apply j i
  let R := L * A⁻¹
  have d : L * R = 1 := by
    unfold R
    rw [← Matrix.mul_assoc,r,Matrix.mul_nonsing_inv _
      (isUnit_iff_ne_zero.mpr a.det_pos.ne')]
  refine ⟨⟨fun i j => L i j,fun i j => R i j,?_,?_⟩⟩
  · intro i j
    change _ = A i j
    have t : (L * L) i j = A i j := by rw [r]
    rw [← t,Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [s j k]
  intro i j
  have t : (L * R) i j = (1 : Mat) i j := by rw [d]
  simpa only [Matrix.mul_apply,Matrix.one_apply] using t

end Normal
end Potential
end Gravity.ClockRecursion
