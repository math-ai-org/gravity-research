module
public import Gravity.ClockMarginal

/-! Information in a product across J independent copies, each made of
n rows. The one-row generator is the one in the spin equation. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockReadout
open SpinWave SpinFourier SpinRows Set Filter Topology ClockSymbol
open scoped ComplexInnerProductSpace ComplexConjugate

variable {σ ι : Type} [Fintype σ] {N : ℕ}

theorem scaleVariance (A : Op (Row σ)) (v : Row σ) (r : ℝ) :
    variance (r • A) v = r^2 * variance A v := by
  have h : expect (r • A) v = r * expect A v := by
    change (⟪v,r • A v⟫).re = _
    rw [← Complex.coe_smul,inner_smul_right]
    simp [expect]
  have eq : centeredRow (r • A) v = r • centeredRow A v :=
    by rw [centeredRow,h,centeredRow,smul_sub,mul_smul]
  rw [variance,eq]
  change ‖r • centeredRow A v v‖^2 = _
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  rfl

theorem powerVariance {v : Row σ} (hv : ‖v‖ = 1) (n : 0 < N)
    {A : Op (Row σ)} (self : IsSelfAdjoint A) :
    variance (block A N) (power v N) = N * variance ((N:ℝ)⁻¹ • A) v := by
  have h := expand (fun _ : Fin N => v) (fun _ : Unit => A) (power v N) ()
  have e : empirical (fun _ : Unit => A) (fun _ : Fin N => v) () = expect A v := by
    simp [empirical,show (N:ℝ) ≠ 0 by positivity]
  rw [err,e] at h
  have eq : centeredRow (block A N) (power v N) (power v N) =
      (N:ℝ)⁻¹ • ∑ i, insert (fun _ : Fin N => v) A i := by
    rw [centeredRow,powerExpect A hv n]
    exact h
  rw [variance,eq,norm_smul,Real.norm_of_nonneg (by positivity),mul_pow,
    product _ (fun _ => hv) A self,scaleVariance]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,variance]
  ring

theorem moving {v : Row σ} (hv : ‖v‖ = 1) (n : 0 < N) (A : Op (Row σ)) :
    0 < 4*N*variance A v ↔ ¬∃ r : ℝ, A v = r • v := by
  constructor
  · rintro pos ⟨r,h⟩
    have hz : expect A v = r := by
      rw [expect,h,← Complex.coe_smul,inner_smul_right,inner_self_eq_norm_sq_to_K,hv]
      simp
    change 0 < 4*(N:ℝ)*‖A v - expect A v • v‖^2 at pos
    simp [h,hz] at pos
  intro move
  have ne : A v - expect A v • v ≠ 0 := sub_ne_zero.mpr (fun h => move ⟨_,h⟩)
  exact mul_pos (by positivity) (sq_pos_of_pos (norm_pos_iff.mpr ne))

variable [Nonempty σ] [Fintype ι] [DecidableEq ι]

theorem copies {v : Row σ} (hv : ‖v‖ = 1) (n : 0 < N)
    {q : ∀ J, Fin J → Many σ N} (unit : ∀ J j, ‖q J j‖ = 1) {o : ι → Op (Row σ)}
    (self : ∀ i, IsSelfAdjoint (o i)) (span : ray v ∈ Submodule.span ℝ (Set.range o))
    (conc : Tendsto (fun J => ‖err (average (average o N) J) (SpinCopy.coordinates o v)
      (tensor (q J))‖) atTop (𝓝 0))
    {f : Test ι} (hf : ∀ z, conj (f z) = f z) :
    Tendsto (fun J => 4 * pulse (average o N) f (q J)^2) atTop
      (𝓝 (4*N*variance (SpinCopy.rowH o N f v) v)) := by
  have pure := pureFromRows hv n unit span conc
  have h := productLimit (normalized hv N) unit pure (SpinRows.hermitian self N) hf
  have pt : SpinCopy.coordinates (average o N) (power v N) = SpinCopy.coordinates o v :=
    funext (fun i => powerExpect (o i) hv n)
  have eq : tangent (average o N) f (SpinCopy.coordinates o v) =
      block (tangent o f (SpinCopy.coordinates o v)) N := (blockLinear ..).symm
  have scale : (N:ℝ)⁻¹ • tangent o f (SpinCopy.coordinates o v) = SpinCopy.rowH o N f v := by
    simp [tangent,SpinCopy.rowH,Finset.smul_sum,mul_smul]
  rw [pt,eq,powerVariance hv n (tangentSelf self _ _),scale,← mul_assoc] at h
  exact h

end Gravity.ClockReadout
