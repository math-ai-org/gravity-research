module
public import Gravity.ClockFourth

/-! Nonlinear pulse on independent copies. For a real symbol the first
variation is the sum of centered one-copy Hamiltonians. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockReadout
open SpinWave SpinFourier SpinRows Set Filter Topology ClockSymbol
open scoped ComplexInnerProductSpace ComplexConjugate

variable {σ ι : Type} [Fintype σ] {N : ℕ}

variable [Fintype ι]

def tangent (o : ι → Op (Row σ)) (f : Test ι) (x : ι → ℝ) : Op (Row σ) :=
  ∑ i, SpinCopy.gradient f x i • o i

theorem tangentSelf {o : ι → Op (Row σ)} (h : ∀ i, IsSelfAdjoint (o i))
    (f : Test ι) (x : ι → ℝ) : IsSelfAdjoint (tangent o f x) := by
  unfold IsSelfAdjoint tangent
  simp only [star_sum, star_smul, star_trivial, show ∀ i, star (o i) = o i from h]

theorem insertLinear (q : Fin N → Row σ) (o : ι → Op (Row σ)) (r : ι → ℝ) (j : Fin N) :
    insert q (∑ i, r i • o i) j = ∑ i, r i • insert q (o i) j := by
  have eq : centeredRow (∑ i, r i • o i) (q j) =
      ∑ i, r i • centeredRow (o i) (q j) := by
    simp only [centeredRow, SpinCopy.linearExpect, Finset.sum_smul,
      smul_sub, Finset.sum_sub_distrib,mul_smul]
  let L := (liftSite (σ := σ) j).restrictScalars ℝ
  change L _ (tensor q) = _
  rw [eq,map_sum,SpinWave.evalSum]
  exact Finset.sum_congr rfl fun _ _ => rfl

theorem horizontalSum {q : Fin N → Row σ} (unit : ∀ j, ‖q j‖ = 1)
    {A : Op (Row σ)} (h : IsSelfAdjoint A) :
    horizontal (tensor q) (∑ j, insert q A j) = ∑ j, insert q A j := by
  have zero (j : Fin N) : ⟪tensor q, insert q A j⟫ = 0 := by
    rw [insert,siteTensor,factor]
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    rw [Function.update_self]
    exact perpendicular h (unit j)
  simp [horizontalApply,zero]

variable [DecidableEq ι]

theorem linearCopies (q : Fin N → Row σ) (o : ι → Op (Row σ)) {f : Test ι}
    (hf : ∀ z, conj (f z) = f z) :
    linear (average o N) f (empirical o q) (tensor q) =
      (N:ℝ)⁻¹ • ∑ j, insert q (tangent o f (empirical o q)) j := by
  have eq (i : ι) : diff f i (point (empirical o q)) =
      (SpinCopy.gradient f (empirical o q) i : ℂ) := by
    rw [SpinCopy.gradient,EuclideanSpace.basisFun_apply,diffApply,realDerivative f hf]
    rfl
  simp only [linear,eq,Complex.coe_smul,expand,tangent,insertLinear]
  rw [Finset.sum_comm (f := fun j i =>
    SpinCopy.gradient f (empirical o q) i • insert q (o i) j),Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_comm,Finset.smul_sum]; rfl

def variance (A : Op (Row σ)) (q : Row σ) := ‖centeredRow A q q‖^2

def avgVariance (A : Op (Row σ)) (q : Fin N → Row σ) := (∑ j, variance A (q j)) / N

theorem linearNorm {q : Fin N → Row σ} (unit : ∀ j, ‖q j‖ = 1)
    {o : ι → Op (Row σ)} (self : ∀ i, IsSelfAdjoint (o i)) {f : Test ι}
    (hf : ∀ z, conj (f z) = f z) (pos : 0 < N) :
    Real.sqrt N * ‖horizontal (tensor q) (linear (average o N) f (empirical o q) (tensor q))‖ =
      Real.sqrt (avgVariance (tangent o f (empirical o q)) q) := by
  have h := tangentSelf self f (empirical o q)
  rw [linearCopies _ _ hf,← Complex.coe_smul,map_smul,Complex.coe_smul,horizontalSum unit h,
    norm_smul,Real.norm_of_nonneg (by positivity)]
  have hv : 0 ≤ avgVariance (tangent o f (empirical o q)) q := by unfold avgVariance variance; positivity
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (by positivity),mul_pow,product q unit _ h,Real.sq_sqrt hv]
  unfold avgVariance variance
  field_simp

variable [Nonempty σ]

def size (o : ι → Op (Row σ)) (f : Test ι) := 6 * SpinMoments.mass f 2 * (∑ i, ‖o i‖)^2

def pulse (o : ι → Op (Row σ)) (f : Test ι) (q : Fin N → Row σ) :=
  strength ((N:ℝ) • quantize (average o N) f) (tensor q) N

theorem independent {q : Fin N → Row σ} (unit : ∀ j, ‖q j‖ = 1)
    {o : ι → Op (Row σ)} (self : ∀ i, IsSelfAdjoint (o i)) {f : Test ι}
    (hf : ∀ z, conj (f z) = f z) (pos : 0 < N) :
    |pulse o f q - Real.sqrt (avgVariance (tangent o f (empirical o q)) q)| ≤
      size o f / Real.sqrt N := by
  rw [← linearNorm unit self hf pos]
  apply compareStrength (tensorUnit unit) (f (point (empirical o q))) _ (by positivity)
  change ‖(N:ℝ) • quantize (average o N) f (tensor q) - _ - _‖ ≤ _
  rw [← smul_sub,← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity)]
  have t := (taylor (SpinRows.hermitian self _) f (empirical o q) (tensor q)).trans
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (secondBound unit self pos)
      (by norm_num)) (SpinMoments.massNonneg f 2))
  apply (mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ (N:ℝ))).trans
  unfold size
  exact le_of_eq (by field_simp; ring)

end Gravity.ClockReadout
