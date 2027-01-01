module
public import Gravity.ClockCanonical

/-! Read the canonical quadratures in an arbitrary Hermitian row matrix.
The two real coefficients are the components of its vacuum column. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockBoson
open ClockTruncation ClockFock ClockPackets Module Filter Topology Complex
open scoped ComplexInnerProductSpace ComplexConjugate

variable {σ : Type} [Fintype σ] [DecidableEq σ]

open Matrix SpinWave
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

def column (B : Op (ClockPackets.One σ)) : Phase σ → ℝ
  | Sum.inl j => (entry B none (some j)).re
  | Sum.inr j => (entry B none (some j)).im

theorem reflection {B : Op (ClockPackets.One σ)} (h : IsSelfAdjoint B) (j : σ) :
    entry B (some j) none = conj (entry B none (some j)) := by
  have e := h.isSymmetric (EuclideanSpace.single none 1) (EuclideanSpace.single (some j) 1)
  rw [EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_left] at e
  simpa [entry] using e.symm

theorem qField (j : σ) (v : Vec σ) :
    field (frame σ) (Sum.inl j) v = up j v + down j v := by
  rw [fieldSum, Finset.sum_eq_single j]
  · simp [frame, fieldApply]
  · intro k _ h
    simp [frame, fieldApply, Ne.symm h]
  · simp

theorem pField (j : σ) (v : Vec σ) :
    field (frame σ) (Sum.inr j) v = I • up j v + (-I) • down j v := by
  rw [fieldSum, Finset.sum_eq_single j]
  · simp [frame, fieldApply]
  · intro k _ h
    simp [frame, fieldApply, Ne.symm h]
  · simp

def readColumn (B : Op (ClockPackets.One σ)) (v : Vec σ) :=
  ∑ i, (column B i : ℂ) • field (frame σ) i v

theorem readMode (z : ℂ) (i : σ) (v : Vec σ) :
    (z.re:ℂ) • (up i v + down i v) + (z.im:ℂ) • (I • up i v + (-I) • down i v) =
      z • up i v + conj z • down i v := by
  rw [smul_add, smul_add, smul_smul, smul_smul, add_add_add_comm, ← add_smul,
    ← add_smul, re_add_im, mul_neg, ← sub_eq_add_neg]
  have e : (z.re:ℂ) - (z.im:ℂ) * I = conj z := by
    simpa [sub_eq_add_neg] using (re_add_im (conj z))
  rw [e]

theorem readQuad {B : Op (ClockPackets.One σ)} (hb : IsSelfAdjoint B) (v : Vec σ) :
    quad B (amplitudes v) = amplitudes (readColumn B v) := by
  have e : readColumn B v = ∑ i, (entry B none (some i) • up i v +
      entry B (some i) none • down i v) := by
    rw [readColumn, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [qField, pField, reflection hb]
    exact readMode _ i v
  rw [e]
  simp only [quad, Fintype.sum_option, limiting, map_sum,
    map_add, map_smul, creation, annihilation, smul_zero, Finset.sum_const_zero,
    zero_add, add_zero, Finset.sum_add_distrib]
  rw [add_comm]
  simp [LinearMap.sum_apply]

theorem centerColumn (B : Op (ClockPackets.One σ)) (v : Vec σ) : centered v (readColumn B v) =
    ∑ i, (column B i : ℂ) • centered v (field (frame σ) i v) := by
  simp only [centered, readColumn, inner_sum, ket, Finset.sum_smul, smul_sub, smul_smul,
    Finset.sum_sub_distrib]

theorem amplitudesCentered (v w : Vec σ) :
    amplitudes (centered v w) = projectOff (amplitudes v) (amplitudes w) := by
  rw [centered, map_sub, map_smul, overlap, projectOff]

variable {ι : Type} {o : ι → Op (ClockPackets.One σ)}

theorem rowCovariance (ho : ∀ i, IsSelfAdjoint (o i)) (v : Vec σ) (i j : ι) :
    (covariance o (amplitudes v) i j).re =
      ∑ a, ∑ b, column (o i) a * column (o j) b * gram v a b := by
  rw [covariance, readQuad (ho i), readQuad (ho j), ← amplitudesCentered, ← amplitudesCentered,
    ← overlap, centerColumn, centerColumn, sum_inner, re_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [inner_sum, re_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [bra, ket, conj_ofReal, ← mul_assoc, ← ofReal_mul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  rfl

def pushCov (D : Cov σ) (o : ι → Op (ClockPackets.One σ)) (i j : ι) :=
  ∑ a, ∑ b, column (o i) a * column (o j) b * (D a b).re

theorem rowLimit (ho : ∀ i, IsSelfAdjoint (o i)) {D : Cov σ} (hp : D.PosSemidef)
    (hs : Dᵀ = D) (p : D * symplectic σ * D = symplectic σ) (i j : ι) :
    Tendsto (fun k => (covariance o (amplitudes (squeezed D (frame σ) k)) i j).re)
      atTop (𝓝 (pushCov D o i j)) := by
  simp_rw [rowCovariance ho]
  exact tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ =>
    (canonical hp hs p a b).const_mul _

end Gravity.ClockBoson
