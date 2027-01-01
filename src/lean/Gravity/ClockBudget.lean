module
public import Gravity.ClockDevice
public import Gravity.ClockUniform

/-! Scalar time paths suffice for the trace budget. They are obtained by
contracting the actual row gradient against arbitrary fixed coefficients. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockBoson
open ClockTruncation ClockFock ClockPackets Module Filter Topology Complex
open scoped ComplexInnerProductSpace ComplexConjugate

variable {σ : Type} [Fintype σ] [DecidableEq σ]

open SpinWave SpinFourier SpinRows ClockSymbol Set
open scoped Matrix ComplexOrder MatrixOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι] {o : ι → Op (ClockPackets.One σ)}

open Matrix

def gradient (o : ι → Op (ClockPackets.One σ)) (F : Test ι) (a : Phase σ) :=
  ∑ i, (ClockPackets.slope o F i).re * column (o i) a

def probe (o : ι → Op (ClockPackets.One σ)) (F : Test ι) (n : ℕ) (z : Phase σ → ℂ) :=
  (∑ a, z a * (gradient o F a : ℂ)) / (Real.sqrt n : ℂ)

theorem regroup (o : ι → Op (ClockPackets.One σ)) (D : Cov σ) (F : Test ι) :
    (∑ i, ∑ j, (ClockPackets.slope o F i).re * (ClockPackets.slope o F j).re *
      pushCov D o i j) =
    ∑ a, ∑ b, gradient o F a * gradient o F b * (D a b).re := by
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

theorem scalarProduct (z w : ℂ) (a b : ℝ) :
    (conj (z * a) * (w * b)).re = a*b*(conj z * w).re := by
  simp [mul_re, mul_im]
  ring

theorem squareRow {β : Type} [Fintype β] (z : β → ℂ) (g : β → ℝ) :
    ‖∑ a, z a * (g a:ℂ)‖^2 = ∑ a, ∑ b, g a * g b * (conj (z a) * z b).re := by
  have e (w : ℂ) : ‖w‖^2 = (conj w * w).re := by
    rw [mul_comm, Complex.mul_conj, ofReal_re, normSq_eq_norm_sq]
  rw [e]
  simp only [map_sum, Finset.sum_mul, Finset.mul_sum, re_sum, scalarProduct]
  rw [Finset.sum_comm]

theorem energyRow (o : ι → Op (ClockPackets.One σ)) (B : Cov σ) (F : Test ι) :
    (∑ a, ∑ b, gradient o F a * gradient o F b * ((Bᴴ * B) a b).re) =
    ∑ k, ‖∑ a, B k a * (gradient o F a : ℂ)‖^2 := by
  simp only [Matrix.mul_apply, conjTranspose_apply, Complex.star_def, re_sum, Finset.mul_sum,
    squareRow]
  conv_lhs =>
    arg 2; ext a
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

theorem widthEq (o : ι → Op (ClockPackets.One σ)) (B : Cov σ) (F : Test ι) (n : ℕ) :
    (model o (Bᴴ * B) n F)^2 = ∑ k, ‖probe o F n (B k)‖^2 := by
  rw [model, regroup, energyRow, div_pow, Real.sq_sqrt (by positivity)]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  rw [probe, norm_div, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow]

omit [DecidableEq σ] in
theorem traceEnergy {m : Type} [Fintype m] (B : Cov σ) (L : Matrix (Phase σ) m ℂ) :
    (Lᴴ * (Bᴴ * B) * L).trace.re = ∑ a, ∑ j, ‖∑ b, B a b * L b j‖^2 := by
  have id : Lᴴ * (Bᴴ * B) * L = (B * L)ᴴ * (B * L) := by
    rw [conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [id, trace, re_sum, Finset.sum_comm (f := fun a j => ‖∑ b, B a b * L b j‖^2)]
  apply Finset.sum_congr rfl
  intro j _
  rw [diag_apply, Matrix.mul_apply, re_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [conjTranspose_apply, Complex.star_def, mul_comm, Complex.mul_conj, ofReal_re, normSq_eq_norm_sq]
  rfl

variable {P : Type} [TopologicalSpace P] {m : Type} [Fintype m]

def represents (W : Device σ ι P) (L : Matrix (Phase σ) m ℂ) (a b : ℝ) :=
  ∀ p ∈ W.K, ∀ z : Phase σ → ℂ, ∀ t ∈ Icc a b, ∃ s ∈ Icc a b, ∃ q dq : ℝ → ℂ,
    ‖probe W.o (W.F t p) W.n z‖ ≤ 2 * ‖q s‖ ∧
    (∀ t ∈ Icc a b, HasDerivAt q (dq t) t) ∧ ContinuousOn dq (Icc a b) ∧
    ClockUniform.cost a b q dq ≤ ∑ j, ‖∑ i, z i * L i j‖^2

theorem budget {W : Device σ ι P} {L : Matrix (Phase σ) m ℂ} {a b : ℝ}
    (r : represents W L a b) {D : Cov σ} (hp : D.PosSemidef)
    {t : ℝ} (ht : t ∈ Icc a b) {p : P} (h : p ∈ W.K) :
    (width W D t p)^2 ≤ 4 * ClockUniform.constant a b * (Lᴴ * D * L).trace.re := by
  let B := CFC.sqrt D
  have e : Bᴴ * B = D := by
    rw [← star_eq_conjTranspose, show star B = B from (CFC.sqrt_nonneg D).isSelfAdjoint]
    exact CFC.sqrt_mul_sqrt_self D (nonneg_iff_posSemidef.mpr hp)
  have pos : 0 ≤ ClockUniform.constant a b := by
    unfold ClockUniform.constant
    split
    · norm_num
    · have := sub_nonneg.mpr (ht.1.trans ht.2)
      positivity
  rw [width, ← e, widthEq, traceEnergy, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨s,hs,q,dq,bound,d,c,cost⟩ := r p h (B i) t ht
  have l := (ClockUniform.control q dq d c hs).trans (mul_le_mul_of_nonneg_left cost pos)
  apply (pow_le_pow_left₀ (norm_nonneg _) bound 2).trans
  rw [mul_pow,mul_assoc]
  rw [show (2:ℝ)^2 = 4 by norm_num]
  exact mul_le_mul_of_nonneg_left l (by norm_num)

end Gravity.ClockBoson
