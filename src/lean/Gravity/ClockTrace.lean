module
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
public import Gravity.Equilibrium

/-! The matrix trace norm and the information bound of Appendix J.
The test space may have a different dimension from the phase space. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockTrace
open Matrix Filter Topology
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

def norm₁ (A : Matrix n n ℂ) : ℝ := (CFC.abs A).trace.re

theorem phase (A : Matrix n n ℂ) : norm₁ (Complex.I • A) = norm₁ A := by
  simp [norm₁, CFC.abs_smul]

theorem spectral {H : Matrix n n ℂ} (h : H.IsHermitian) :
    norm₁ H = ∑ i, |h.eigenvalues i| := by
  rw [norm₁, CFC.abs_eq_cfc_norm H h.isSelfAdjoint, h.cfc_eq, IsHermitian.cfc,
    Unitary.conjStarAlgAut_apply, trace_mul_cycle, Unitary.coe_star_mul_self, one_mul,
    trace_diagonal, Complex.re_sum]
  simp

/-- Evaluate both positive forms on the same eigenvectors. This avoids
assuming a trace norm triangle inequality. -/
theorem dominated {H P : Matrix n n ℂ} (h : H.IsHermitian)
    (plus : (P + H).PosSemidef) (minus : (P - H).PosSemidef) :
    norm₁ H ≤ P.trace.re := by
  let U := h.eigenvectorUnitary
  let Q := (U.val)ᴴ * P * U.val
  have tr : Q.trace = P.trace := by
    unfold Q
    rw [trace_mul_cycle, ← star_eq_conjTranspose, U.property.2, one_mul]
  have diag : U.valᴴ * H * U.val = diagonal (RCLike.ofReal ∘ h.eigenvalues) := by
    simpa [Unitary.conjStarAlgAut_apply, U, ← star_eq_conjTranspose] using
      h.conjStarAlgAut_star_eigenvectorUnitary
  rw [spectral h, ← tr, trace, Complex.re_sum]
  apply Finset.sum_le_sum
  intro i _
  have hp := (Complex.nonneg_iff.mp ((plus.conjTranspose_mul_mul_same U.val).diag_nonneg
    (i := i))).1
  have hm := (Complex.nonneg_iff.mp ((minus.conjTranspose_mul_mul_same U.val).diag_nonneg
    (i := i))).1
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, diag,
    Matrix.add_apply, Matrix.sub_apply, diagonal_apply_eq, Function.comp_apply,
    Complex.add_re, Complex.sub_re] at hp hm
  change 0 ≤ (Q i i).re + h.eigenvalues i at hp
  change 0 ≤ (Q i i).re - h.eigenvalues i at hm
  change |h.eigenvalues i| ≤ (Q i i).re
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Equation (J.11) for any complex tangent Gram matrix. -/
theorem information {G B : Matrix n n ℂ} (pos : G.PosSemidef)
    (bracket : Complex.I • B = G - Gᵀ) :
    2 * norm₁ B ≤ ∑ i, 4 * (G i i).re := by
  have a : (G + Gᵀ + (G - Gᵀ)).PosSemidef := by
    rw [show G + Gᵀ + (G - Gᵀ) = G + G by abel]
    exact pos.add pos
  have b : (G + Gᵀ - (G - Gᵀ)).PosSemidef := by
    rw [show G + Gᵀ - (G - Gᵀ) = Gᵀ + Gᵀ by abel]
    exact pos.transpose.add pos.transpose
  have t := dominated (pos.isHermitian.sub pos.transpose.isHermitian) a b
  rw [← bracket, phase, trace_add, trace_transpose, Complex.add_re, trace, Complex.re_sum] at t
  rw [← Finset.mul_sum]
  simp only [Matrix.diag_apply] at t
  linarith

theorem roots {H : Matrix n n ℂ} (h : H.IsHermitian) :
    norm₁ H = (H.charpoly.roots.map (fun z : ℂ => |z.re|)).sum := by
  rw [spectral h, h.roots_charpoly_eq_eigenvalues, Multiset.map_map]
  rfl

/-- Cyclicity of nonzero eigenvalues, with zero padding on both sides. -/
theorem rectangular (A : Matrix n m ℂ) (B : Matrix m n ℂ) (H : Matrix n n ℂ)
    (h : H.IsHermitian) (k : (B*A).IsHermitian)
    (eq : H.charpoly = (A*B).charpoly) : norm₁ H = norm₁ (B*A) := by
  have t := congrArg (fun p : Polynomial ℂ => (p.roots.map (fun z : ℂ => |z.re|)).sum)
    (Matrix.charpoly_mul_comm' A B)
  rw [roots h, roots k, eq]
  have pad (p : Polynomial ℂ) (hp : p ≠ 0) (r : ℕ) :
      (((Polynomial.X ^ r)*p).roots.map (fun z : ℂ => |z.re|)).sum =
      (p.roots.map (fun z : ℂ => |z.re|)).sum := by
    rw [Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) hp)]
    simp
    induction r with
    | zero => simp
    | succ r ih => simp [succ_nsmul, ih]
  exact (pad _ (Matrix.charpoly_monic _).ne_zero _).symm.trans
    (t.trans (pad _ (Matrix.charpoly_monic _).ne_zero _))

/-- At zero regularization the trace norms agree even for singular L. -/
theorem unregularized (L : Matrix n m ℂ) (W : Matrix n n ℂ) (hw : W.IsHermitian) :
    let a := CFC.sqrt (L * Lᴴ)
    norm₁ (a * W * a) = norm₁ (Lᴴ * W * L) := by
  intro a
  have ha : a.IsHermitian := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
  have sq : a * a = L * Lᴴ := CFC.sqrt_mul_sqrt_self _
    (nonneg_iff_posSemidef.mpr (posSemidef_self_mul_conjTranspose _))
  rw [Matrix.mul_assoc Lᴴ W]
  apply rectangular (W*L) Lᴴ (a*W*a)
  · unfold IsHermitian
    rw [conjTranspose_mul, conjTranspose_mul, ha.eq, hw.eq, Matrix.mul_assoc]
  · unfold IsHermitian
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, hw.eq, Matrix.mul_assoc]
  · rw [Matrix.mul_assoc a W, charpoly_mul_comm, Matrix.mul_assoc W a, sq, Matrix.mul_assoc W L]


def root (L : Matrix n m ℂ) (δ : ℝ) := CFC.sqrt (L * Lᴴ + δ • (1 : Matrix n n ℂ))

omit [DecidableEq m] in
theorem rootUnit (L : Matrix n m ℂ) {δ : ℝ} (hd : 0 < δ) :
    IsUnit (root L δ) ∧ (root L δ).PosSemidef ∧
    root L δ * root L δ = L*Lᴴ + δ • (1 : Matrix n n ℂ) := by
  have pos : (L * Lᴴ + δ • (1 : Matrix n n ℂ)).PosDef :=
    PosDef.posSemidef_add (posSemidef_self_mul_conjTranspose L) (PosDef.one.smul hd)
  have sq : root L δ * root L δ = L * Lᴴ + δ • (1 : Matrix n n ℂ) :=
    CFC.sqrt_mul_sqrt_self _ (nonneg_iff_posSemidef.mpr pos.posSemidef)
  refine ⟨?_, nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _), sq⟩
  exact (IsUnit.mul_iff.mp (sq.symm ▸ pos.isUnit : IsUnit (root L δ * root L δ))).1

theorem regularization (L : Matrix n m ℂ) {W : Matrix n n ℂ} (hw : W.IsHermitian) :
    Tendsto (fun δ => norm₁ (root L δ * W * root L δ)) (𝓝[>] (0 : ℝ))
      (𝓝 (norm₁ (Lᴴ * W * L))) := by
  have pos := nonneg_iff_posSemidef.mpr (posSemidef_self_mul_conjTranspose L)
  have lim : Tendsto (fun δ : ℝ => L*Lᴴ + δ • (1 : Matrix n n ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 (L*Lᴴ)) := by
    have c : Continuous (fun δ : ℝ => L * Lᴴ + δ • (1 : Matrix n n ℂ)) := by fun_prop
    simpa using (c.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
  have r : Tendsto (root L) (𝓝[>] (0 : ℝ)) (𝓝 (CFC.sqrt (L * Lᴴ))) := by
    refine (CFC.continuousOn_sqrt _ pos).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨lim, ?_⟩)
    filter_upwards [self_mem_nhdsWithin] with δ hd
    change 0 ≤ L * Lᴴ + δ • (1 : Matrix n n ℂ)
    rw [← (rootUnit L hd).2.2]
    exact nonneg_iff_posSemidef.mpr (by
      simpa [sq] using (rootUnit L hd).2.1.pow 2)
  have ct : Continuous (norm₁ : Matrix n n ℂ → ℝ) := by
    have t : Continuous (fun A : Matrix n n ℂ => A.trace.re) := by
      simp only [trace, Complex.re_sum, diag_apply]
      fun_prop
    exact t.comp CFC.continuous_abs
  rw [← unregularized L W hw]
  exact (ct.tendsto _).comp ((r.mul tendsto_const_nhds).mul r)

end Gravity.ClockTrace
