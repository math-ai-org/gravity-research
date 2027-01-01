module
public import Gravity.ClockDecay
public import Gravity.ClockSqueeze
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! Cayley transform of twice a pure covariance. Purity makes the
transform anticommute with the complex structure. Positivity gives the strict norm gap. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockBoson
open ClockTruncation ClockFock ClockPackets Module Filter Topology Complex
open scoped ComplexInnerProductSpace ComplexConjugate

variable {σ : Type} [Fintype σ] [DecidableEq σ]

open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {α : Type} [Fintype α] [DecidableEq α] {D J : Matrix α α ℂ}

def cayley (D : Matrix α α ℂ) := 1 - (D+1)⁻¹ - (D+1)⁻¹

theorem invertibleCov (h : D.PosSemidef) (p : D * J * D = J) (jj : J * J = -1) :
    D.PosDef := by
  apply h.posDef_iff_isUnit.mpr
  have e : D * (J*D*(-J)) = 1 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, p, Matrix.mul_neg, jj, neg_neg]
  apply (isUnit_iff_isUnit_det _).mpr
  apply isUnit_iff_ne_zero.mpr
  have r := congrArg Matrix.det e
  rw [det_mul, det_one] at r
  exact left_ne_zero_of_mul_eq_one r

theorem cayleyEq (h : D.PosSemidef) :
    (D+1) * cayley D = D-1 ∧ cayley D * (D+1) = D-1 := by
  have hu : IsUnit (D+1).det := (isUnit_iff_isUnit_det _).mp
    (CStarAlgebra.isUnit_of_le 1 (show 1 ≤ D+1 from
      le_add_of_nonneg_left (nonneg_iff_posSemidef.mpr h)))
  unfold cayley
  constructor
  · rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one, mul_nonsing_inv _ hu]
    abel
  · rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, nonsing_inv_mul _ hu]
    abel

theorem transposeCayley (hs : Dᵀ = D) : (cayley D)ᵀ = cayley D := by
  simp [cayley, transpose_nonsing_inv, hs]

theorem anti (h : D.PosSemidef) (p : D * J * D = J) :
    J * cayley D = -(cayley D * J) := by
  obtain ⟨l,r⟩ := cayleyEq h
  have u := (CStarAlgebra.isUnit_of_le 1 (show 1 ≤ D+1 from
      le_add_of_nonneg_left (nonneg_iff_posSemidef.mpr h)))
  apply eq_neg_of_add_eq_zero_left
  apply u.mul_right_inj.mp
  apply u.mul_left_inj.mp
  rw [Matrix.mul_zero, Matrix.zero_mul]
  calc
    _ = (D+1)*J*(cayley D*(D+1)) + ((D+1)*cayley D)*J*(D+1) := by noncomm_ring
    _ = (D+1)*J*(D-1) + (D-1)*J*(D+1) := by rw [l,r]
    _ = (D*J*D-J)+(D*J*D-J) := by noncomm_ring
    _ = 0 := by rw [p, sub_self, add_zero]

theorem gap {R : Matrix α α ℂ} (h : (1 - Rᴴ * R).PosDef) : ‖R‖ < 1 := by
  nontriviality Matrix α α ℂ
  have strict := h.isUnit.isStrictlyPositive (nonneg_iff_posSemidef.mpr h.posSemidef)
  obtain ⟨r,hr,hle⟩ := (CFC.exists_pos_algebraMap_le_iff (1 - Rᴴ * R) h.isHermitian.isSelfAdjoint).mpr
    fun x hx => strict.spectrum_pos hx
  let t := min r (1/2)
  have ht : 0 < t := lt_min hr (by norm_num)
  have hp : 0 ≤ 1 - t := sub_nonneg.mpr ((min_le_right _ _).trans (by norm_num))
  have le : Rᴴ * R ≤ algebraMap ℝ (Matrix α α ℂ) (1 - t) := by
    rw [map_sub, map_one, le_sub_comm]
    exact (algebraMap_mono (Matrix α α ℂ) (min_le_left _ _)).trans hle
  have hn := (CStarAlgebra.norm_le_iff_le_algebraMap _ hp
    (nonneg_iff_posSemidef.mpr (posSemidef_conjTranspose_mul_self R))).mpr le
  rw [l2_opNorm_conjTranspose_mul_self] at hn
  nlinarith

theorem cayleyNorm (h : D.PosDef) : ‖cayley D‖ < 1 := by
  obtain ⟨_,r⟩ := cayleyEq h.posSemidef
  have u := (h.add Matrix.PosDef.one).isUnit
  let A := D+1
  let P := 1 - (cayley D)ᴴ * cayley D
  have e : Aᴴ * P * A = (D+D) + (D+D) := by
    unfold P
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, ← Matrix.mul_assoc,
      ← conjTranspose_mul, Matrix.mul_assoc, show cayley D * A = D-1 from r]
    unfold A
    rw [conjTranspose_sub, conjTranspose_add, h.isHermitian.eq, conjTranspose_one]
    noncomm_ring
  have hu := (isUnit_iff_isUnit_det _).mp u
  have eq : (A⁻¹)ᴴ * ((D+D)+(D+D)) * A⁻¹ = P := by
    rw [← e, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← conjTranspose_mul,
      mul_nonsing_inv _ hu, conjTranspose_one, Matrix.one_mul, Matrix.mul_assoc, mul_nonsing_inv _ hu,
      Matrix.mul_one]
  apply gap
  change P.PosDef
  rw [← eq]
  apply ((h.add h).add (h.add h)).conjTranspose_mul_mul_same
  exact (mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det A⁻¹).mpr (isUnit_det_of_left_inverse (mul_nonsing_inv A hu))))

end Gravity.ClockBoson
