module
public import Gravity.ClockTrace

/-! Appendix J.4. We work in the complexification of a real phase space
and store twice the covariance, so purity is D J D = J. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockSqueeze
open Matrix Filter Topology ClockTrace
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

def twice (a J : Matrix n n ℂ) := a⁻¹ * CFC.abs (a * J * a) * a⁻¹

omit [Fintype n] [DecidableEq n] in
theorem hermitian {J : Matrix n n ℂ} (hj : Jᴴ = -J) :
    (Complex.I • J).IsHermitian := by
  unfold IsHermitian
  simp [conjTranspose_smul, hj]

theorem symmetricRoot {A : Matrix n n ℂ} (pos : A.PosSemidef) (sym : Aᵀ = A) :
    (CFC.sqrt A)ᵀ = CFC.sqrt A := by
  apply Eq.symm
  apply CFC.sqrt_unique
  · rw [← transpose_mul, CFC.sqrt_mul_sqrt_self A (nonneg_iff_posSemidef.mpr pos), sym]
  · exact nonneg_iff_posSemidef.mpr
      (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).transpose

theorem symmetric {a J : Matrix n n ℂ} (ha : aᵀ = a) (hs : Jᵀ = -J)
    (hp : a.PosSemidef) (hj : Jᴴ = -J) : (twice a J)ᵀ = twice a J := by
  let S := a * J * a
  have sk : Sᴴ = -S := by simp [S, hp.isHermitian.eq, hj, Matrix.mul_assoc]
  have tr : Sᵀ = -S := by simp [S, ha, hs, Matrix.mul_assoc]
  have modsym : (CFC.abs S)ᵀ = CFC.abs S := by
    apply symmetricRoot (posSemidef_conjTranspose_mul_self S)
    rw [sk, neg_mul, transpose_neg, transpose_mul, tr, neg_mul, mul_neg, neg_neg]
  change (a⁻¹ * CFC.abs S * a⁻¹)ᵀ = _
  rw [transpose_mul, transpose_mul, transpose_nonsing_inv, ha, modsym, ← Matrix.mul_assoc]
  rfl

/-- Derive the modulus identities from skew adjointness, including the
commutation used in the algebraic purity lemma. -/
theorem pure {a J : Matrix n n ℂ} (u : IsUnit a) (pos : a.PosSemidef)
    (hj : Jᴴ = -J) (jj : J*J = -1) : twice a J * J * twice a J = J := by
  let S := a * J * a
  have sk : star S = -S := by
    simp [S, star_eq_conjTranspose, pos.isHermitian.eq, hj, Matrix.mul_assoc]
  have normal : IsStarNormal S := ⟨by show star S * S = S * star S; rw [sk, neg_mul, mul_neg]⟩
  have mod : CFC.abs S * CFC.abs S = -(S*S) := by rw [CFC.abs_mul_abs, sk, neg_mul]
  have t := Equilibrium.squeezedPure u.unit J (CFC.abs S) jj mod (CFC.commute_abs_self S normal).eq
  simpa only [twice, S, coe_units_inv, IsUnit.unit_spec] using t

theorem positive {a J : Matrix n n ℂ} (u : IsUnit a) (hp : a.PosSemidef)
    (hj : Jᴴ = -J) : (twice a J).PosSemidef ∧
      (twice a J + Complex.I • J).PosSemidef ∧ (twice a J - Complex.I • J).PosSemidef := by
  let S := a*J*a
  have h : IsSelfAdjoint (Complex.I • S) := (hermitian (J := S)
    (by simp [S, hp.isHermitian.eq, hj, Matrix.mul_assoc])).isSelfAdjoint
  have mod : CFC.abs (Complex.I • S) = CFC.abs S := by simp [CFC.abs_smul]
  have x : (CFC.abs S + Complex.I • S).PosSemidef := by
    rw [← mod, CFC.abs_add_self _ h, ← nonneg_iff_posSemidef]
    exact nsmul_nonneg (CFC.posPart_nonneg _) _
  have y : (CFC.abs S - Complex.I • S).PosSemidef := by
    rw [← mod, CFC.abs_sub_self _ h, ← nonneg_iff_posSemidef]
    exact nsmul_nonneg (CFC.negPart_nonneg _) _
  have inv : a⁻¹ * (Complex.I • S) * a⁻¹ = Complex.I • J := by
    let := u.invertible
    rw [Matrix.mul_smul, Matrix.smul_mul]
    unfold S
    rw [Matrix.mul_assoc a J, inv_mul_cancel_left_of_invertible, mul_inv_cancel_right_of_invertible]
  have adj := hp.inv.isHermitian.eq
  have p := (nonneg_iff_posSemidef.mp (CFC.abs_nonneg S)).conjTranspose_mul_mul_same a⁻¹
  have plus := x.conjTranspose_mul_mul_same a⁻¹
  have minus := y.conjTranspose_mul_mul_same a⁻¹
  rw [adj, Matrix.mul_add, Matrix.add_mul, inv] at plus
  rw [adj, Matrix.mul_sub, Matrix.sub_mul, inv] at minus
  rw [adj] at p
  exact ⟨p, plus, minus⟩

omit [DecidableEq n] in
/-- The lower bound applies to any covariance obeying the two
uncertainty inequalities, whether or not it is pure. -/
theorem lower (L : Matrix n m ℂ) {D J : Matrix n n ℂ} (hj : Jᴴ = -J)
    (p : (D + Complex.I • J).PosSemidef) (q : (D - Complex.I • J).PosSemidef) :
    norm₁ (Lᴴ * J * L) ≤ (Lᴴ * D * L).trace.re := by
  have x := p.conjTranspose_mul_mul_same L
  have y := q.conjTranspose_mul_mul_same L
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul] at x
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul] at y
  rw [← phase]
  exact dominated (hermitian (by simp [hj, Matrix.mul_assoc])) x y

omit [DecidableEq m] in
theorem upper (L : Matrix n m ℂ) (J : Matrix n n ℂ) {a : Matrix n n ℂ}
    (u : IsUnit a) {δ : ℝ} (hd : 0 < δ) (sq : a*a = L*Lᴴ + δ • (1 : Matrix n n ℂ))
    (pos : (twice a J).PosSemidef) :
    (Lᴴ * twice a J * L).trace.re ≤ norm₁ (a * J * a) := by
  let := u.invertible
  have full : (a*a*twice a J).trace = (CFC.abs (a*J*a)).trace := by
    rw [trace_mul_cycle, twice, inv_mul_cancel_right_of_invertible,
      trace_mul_cycle, mul_inv_of_invertible, one_mul]
  rw [sq, Matrix.add_mul, trace_add, Matrix.smul_mul, one_mul] at full
  have nonneg := (Complex.nonneg_iff.mp (pos.smul hd.le).trace_nonneg).1
  unfold norm₁
  rw [← full, Complex.add_re, trace_mul_cycle Lᴴ]
  exact le_add_of_nonneg_right nonneg

/-- Equation (J.10) with arbitrarily small excess over (J.11). No rank
hypothesis on the joint gradients, nor a choice of covariance, is needed. -/
theorem nearOptimal (L : Matrix n m ℂ) (realL : Lᴴ = Lᵀ)
    (J : Matrix n n ℂ) (hj : Jᴴ = -J) (hs : Jᵀ = -J) (jj : J * J = -1)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      let D := twice (root L δ) J
      Dᵀ = D ∧ D.PosSemidef ∧ (D + Complex.I • J).PosSemidef ∧
        (D - Complex.I • J).PosSemidef ∧ D * J * D = J ∧
        2*norm₁ (Lᴴ * J * L) ≤ 2*(Lᴴ * D * L).trace.re ∧
        2*(Lᴴ * D * L).trace.re ≤ 2*norm₁ (Lᴴ * J * L) + ε := by
  have lim := regularization L (hermitian hj)
  simp only [Matrix.mul_smul, Matrix.smul_mul, phase] at lim
  have close := lim.eventually (gt_mem_nhds
    (lt_add_of_pos_right (norm₁ (Lᴴ * J * L)) (half_pos he)))
  have hdx27 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨δ, hd, hδ⟩ := (hdx27.and close).exists
  obtain ⟨unit, hp, sq⟩ := rootUnit L hd
  obtain ⟨p, x, y⟩ := positive unit hp hj
  have sym : (root L δ)ᵀ = root L δ := by
    apply symmetricRoot
    · rw [← sq]
      simpa [pow_two] using hp.pow 2
    · rw [realL, transpose_add, transpose_mul, transpose_transpose, transpose_smul,
        transpose_one]
  have lo := lower L hj x y
  have hi := upper L J unit hd sq p
  refine ⟨δ, hd, symmetric sym hs hp hj, p, x, y, pure unit hp hj jj, ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_left lo (by norm_num)
  · linarith

end Gravity.ClockSqueeze
