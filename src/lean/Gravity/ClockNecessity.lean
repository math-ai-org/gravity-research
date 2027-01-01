module
public import Gravity.ClockDevice
public import Gravity.ClockReadout

/-! Necessity of weak closure for real row symbols. The commutator
limit is derived from the measured operators and concentration. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockSymbol
open SpinFourier SpinWave SpinLimit ClockDuhamel MeasureTheory Complex
open scoped Real FourierTransform

variable {ι E : Type} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open Filter Topology SpinRows
open scoped ComplexInnerProductSpace ComplexConjugate

omit [CompleteSpace E] in
theorem projectComm (A B : Op E) (a : A.toLinearMap.IsSymmetric) (b : B.toLinearMap.IsSymmetric)
    {v : E} (hv : ‖v‖ = 1) :
    ‖⟪v,(I • (A*B - B*A)) v⟫‖ ≤ 2*(‖horizontal v (A v)‖ * ‖horizontal v (B v)‖) := by
  have ea : conj ⟪v,A v⟫ = ⟪v,A v⟫ := (inner_conj_symm _ _).trans (a v v)
  have eb : conj ⟪v,B v⟫ = ⟪v,B v⟫ := (inner_conj_symm _ _).trans (b v v)
  have e (w u : E) :
      ⟪horizontal v w,horizontal v u⟫ = ⟪w,u⟫ - conj ⟪v,w⟫ * ⟪v,u⟫ := by
    rw [horizontalApply, horizontalApply, inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K,
      hv, inner_conj_symm]
    simp only [RCLike.ofReal_one, one_pow]
    ring
  let x := horizontal v (A v)
  let y := horizontal v (B v)
  have id : ⟪v,A (B v) - B (A v)⟫ = ⟪x,y⟫ - ⟪y,x⟫ := by
    have h (T : Op E) (p : T.toLinearMap.IsSymmetric) (w : E) : ⟪v,T w⟫ = ⟪T v,w⟫ := (p v w).symm
    unfold x y
    rw [inner_sub_right, h A a, h B b, e, e, ea, eb, mul_comm ⟪v,A v⟫]
    abel
  change ‖⟪v,I • (A (B v) - B (A v))⟫‖ ≤ _
  rw [inner_smul_right, norm_mul, norm_I, one_mul, id, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (norm_inner_le_norm x y)
    ((norm_inner_le_norm y x).trans_eq (mul_comm _ _)))

theorem measuredComm (A B : Op E) (a : IsSelfAdjoint A) (b : IsSelfAdjoint B)
    {J : ℝ} (hj : 0 < J) {v : E} (hv : ‖v‖ = 1) :
    ‖⟪v,(I • (A*B - B*A)) v⟫‖ ≤ J * (2 * strength A v J * strength B v J) := by
  apply (projectComm A B a.isSymmetric b.isSymmetric hv).trans_eq
  rw [strength, strength, mul_assoc 2, div_mul_div_comm, Real.mul_self_sqrt hj.le,
    ← mul_div_assoc, mul_div_cancel₀ _ hj.ne']

variable [DecidableEq ι]

theorem principalBound {O : ι → Op E} {c : ι → ι → ι → ℝ} {J L : ℝ}
    (ho : ∀ i, IsSelfAdjoint (O i)) (law : LieLaw O J c) (op : ∀ i, ‖O i‖ ≤ L)
    (hj : 0 < J) (hl : 0 ≤ L) {f g : Test ι}
    (hf : ∀ y, conj (f y) = f y) (hg : ∀ y, conj (g y) = g y)
    {v : E} (hv : ‖v‖ = 1) :
    ‖⟪v,quantize O (principal c f g) v⟫‖ ≤ errorCost c L f g / J +
      2 * strength (J • quantize O f) v J * strength (J • quantize O g) v J := by
  let A := J • quantize O f
  let B := J • quantize O g
  let P := quantize O (principal c f g)
  let R := I • (A*B-B*A)
  have s (u : Test ι) (h : ∀ y, conj (u y) = u y) : IsSelfAdjoint (J • quantize O u) := by
    rw [IsSelfAdjoint, star_smul, star_trivial, show star (quantize O u) = _ from SpinFourier.hermitian ho u h]
  have e : ‖R - J • P‖ ≤ errorCost c L f g := commutator ho law op hj hl f g
  have t := (norm_inner_le_norm (𝕜 := ℂ) v ((R-J • P) v)).trans
    (mul_le_mul_of_nonneg_left ((R-J • P).le_of_opNorm_le e v) (norm_nonneg _))
  change ‖⟪v,R v - J • P v⟫‖ ≤ _ at t
  rw [hv, one_mul, mul_one, inner_sub_right, norm_sub_rev] at t
  have lim := (norm_le_norm_sub_add ⟪v,J • P v⟫ ⟪v,R v⟫).trans
    (add_le_add t (measuredComm A B (s f hf) (s g hg) hj hv))
  rw [← Complex.coe_smul, inner_smul_right, norm_mul, norm_real, Real.norm_of_nonneg hj.le] at lim
  rw [← mul_le_mul_iff_right₀ hj, mul_add, mul_div_cancel₀ _ hj.ne']
  exact lim

open ClockBoson

variable {σ P : Type} [Fintype σ] [DecidableEq σ] [TopologicalSpace P]

def reading (W : Device σ ι P) (f : Test ι) (J : ℕ) (v : Many (Option σ) (W.n*J)) :=
  4 * strength ((J:ℝ) • quantize (average W.o (W.n*J)) f) v J ^ 2

theorem necessity (W : Device σ ι P) {f g : Test ι}
    (hf : ∀ z, conj (f z) = f z) (hg : ∀ z, conj (g z) = g z)
    (x : ι → ℝ) (ψ : ∀ J, Many (Option σ) (W.n*J)) (unit : ∀ J, ‖ψ J‖ = 1)
    (conc : Tendsto (fun J => ‖err (average W.o (W.n*J)) x (ψ J)‖) atTop (𝓝 0))
    {ε : ℝ} (silent : ∀ᶠ J in atTop, reading W f J (ψ J) < ε ∧ reading W g J (ψ J) < ε) :
    ‖fderiv ℝ g (point x) (velocity (scaled W.n W.c) f (point x))‖ ≤ ε / 2 := by
  let c := scaled W.n W.c
  let L := ∑ i, ‖W.o i‖
  let O (J : ℕ) := average W.o (W.n*J)
  have h (J : ℕ) : ∀ i, IsSelfAdjoint (O J i) := SpinRows.hermitian W.self _
  have hlim := (ClockReadout.mean O h ψ unit x conc (principal c f g)).norm
  have e : Tendsto (fun J : ℕ => errorCost c L f g / J + ε/2) atTop (𝓝 (ε/2)) := by
    simpa using ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop
      (errorCost c L f g)).add_const (ε/2)
  rw [← principalApply _ f hf]
  apply le_of_tendsto_of_tendsto hlim e
  filter_upwards [silent, eventually_gt_atTop 0] with J hj pos
  have op (i : ι) : ‖O J i‖ ≤ L := (SpinRows.uniform W.o (Nat.mul_pos W.positive pos) i).trans
    (Finset.single_le_sum (f := fun j => ‖W.o j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i))
  apply (principalBound (h J) (averageLaw W.law W.positive pos) op
    (by positivity) (by unfold L; positivity) hf hg (unit J)).trans
  apply add_le_add le_rfl
  let a := strength ((J:ℝ) • quantize (O J) f) (ψ J) J
  let b := strength ((J:ℝ) • quantize (O J) g) (ψ J) J
  change 4*a^2 < ε ∧ 4*b^2 < ε at hj
  change 2*a*b ≤ ε/2
  nlinarith [sq_nonneg (a-b)]

variable {S T K : ℕ → Type} [∀ M, Fintype (S M)] [∀ M, DecidableEq (S M)]
  [∀ M, Fintype (T M)] [∀ M, DecidableEq (T M)]
  [∀ M, TopologicalSpace (K M)]

/-- No hypothesis on the finite spin commutator is required. The only
remaining bracket limit here is a limit of classical directional derivatives. -/
theorem weakClosure (W : ∀ M, Device (S M) (T M) (K M)) (f g : ∀ M, Test (T M))
    (hf : ∀ M z, conj (f M z) = f M z) (hg : ∀ M z, conj (g M z) = g M z)
    (x : ∀ M, T M → ℝ) (ψ : ∀ M J, Many (Option (S M)) ((W M).n*J))
    (unit : ∀ M J, ‖ψ M J‖ = 1)
    (conc : ∀ M, Tendsto (fun J =>
      ‖err (average (W M).o ((W M).n*J)) (x M) (ψ M J)‖) atTop (𝓝 0))
    (silent : ∀ ε : ℝ, 0 < ε → ∀ᶠ M in atTop, ∀ᶠ J in atTop,
      reading (W M) (f M) J (ψ M J) < ε ∧ reading (W M) (g M) J (ψ M J) < ε)
    {bracket : ℂ} (limit : Tendsto (fun M => fderiv ℝ (g M) (point (x M))
      (velocity (scaled (W M).n (W M).c) (f M) (point (x M)))) atTop (𝓝 bracket)) :
    bracket = 0 := by
  by_contra ne
  have pos := norm_pos_iff.mpr ne
  have b : ‖bracket‖ ≤ ‖bracket‖ / 2 := by
    apply le_of_tendsto limit.norm
    filter_upwards [silent _ pos] with M h
    exact necessity (W M) (hf M) (hg M) (x M) (ψ M) (unit M) (conc M) h
  linarith

end Gravity.ClockSymbol
