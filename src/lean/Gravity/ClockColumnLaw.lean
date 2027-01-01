module
public import Gravity.ClockApparatus

/-! The factor of two relating real vacuum columns and the commutator
is fixed by the normalization of the canonical row quadratures. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockDecode
open Set Filter Topology ClockBoson SpinRows SpinWave SpinFourier ClockSymbol ClockPackets
open Matrix
open ClockQuadratureTime
open scoped ComplexConjugate ComplexInnerProductSpace
variable {σ τ ι κ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ]
  [Fintype ι] [DecidableEq ι] [Fintype κ]
variable {o : ι → Op (ClockPackets.One σ)} {c : ι → ι → ι → ℝ}

omit [DecidableEq ι] [Fintype ι] in
theorem columnsImag (ho : ∀ i, IsSelfAdjoint (o i)) (i j : ι) :
    pushCov (symplectic σ) o i j = ⟪o i reference,o j reference⟫.im := by
  have e (k : ι) : (o k reference none).im = 0 := by
    have r : conj ⟪reference,o k reference⟫ = ⟪reference,o k reference⟫ :=
      (inner_conj_symm _ _).trans ((ho k).isSymmetric _ _)
    simpa [reference,EuclideanSpace.inner_single_left] using Complex.conj_eq_iff_im.mp r
  rw [PiLp.inner_apply,Fintype.sum_option,Complex.add_im,Complex.im_sum]
  simp [pushCov,Fintype.sum_sum_type,symplectic,column,Matrix.one_apply,
    RCLike.inner_apply,Complex.mul_im,e,entry,← Finset.sum_add_distrib]
  simp only [apply_ite Complex.re,Complex.one_re,Complex.zero_re,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte,← Finset.sum_neg_distrib,← Finset.sum_add_distrib]
  unfold reference
  exact Finset.sum_congr rfl fun k _ => by ring

omit [DecidableEq ι] in
theorem columnsLaw (ho : ∀ i, IsSelfAdjoint (o i)) (law : LieLaw o 1 c) (i j : ι) :
    ∑ b, c i j b * centerPoint o b = -2 * pushCov (symplectic σ) o i j := by
  have e := law i j
  rw [one_smul] at e
  have h := congrArg (fun A => expect A reference) e
  rw [SpinCopy.linearExpect] at h
  rw [columnsImag ho]
  refine h.symm.trans ?_
  change ⟪reference,Complex.I • o i (o j reference) - o j (Complex.I • o i reference)⟫.re = _
  have sym (a b : ι) : ⟪reference,o a (o b reference)⟫ = ⟪o a reference,o b reference⟫ :=
    ((ho a).isSymmetric _ _).symm
  rw [map_smul,inner_sub_right,inner_smul_right,inner_smul_right,
    sym i j,sym j i,
    ← inner_conj_symm (o j reference) (o i reference)]
  simp only [Complex.sub_re,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.conj_im]
  ring

theorem mixed (o : ι → Op (ClockPackets.One σ)) (D : Cov σ) (f g : Test ι) :
    (∑ i, ∑ j, (ClockPackets.slope o f i).re * (ClockPackets.slope o g j).re *
      pushCov D o i j) =
    ∑ a, ∑ b, gradient o f a * gradient o g b * (D a b).re := by
  simp only [gradient, pushCov, Finset.mul_sum, Finset.sum_mul]
  conv_lhs =>
    arg 2; ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  conv_lhs =>
    arg 2; ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end Gravity.ClockDecode
