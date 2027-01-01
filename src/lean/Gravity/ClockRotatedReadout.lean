module
public import Gravity.ClockStaticPair
public import Gravity.ClockProductPulse

/-! Arbitrary product preparations on the rotated row chart.
The spanning property follows from the original Hermitian basis. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockReadout
open SpinWave SpinFourier SpinRows Set Filter Topology ClockSymbol SpinCopy
open ClockPackets (reference centerPoint)
open scoped ComplexInnerProductSpace ComplexConjugate
variable {σ τ ι : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [Fintype ι]

omit [Fintype ι] in
theorem rotatedSpan (U : Row τ ≃ₗᵢ[ℂ] ClockPackets.One σ)
    {o : ι → Op (Row τ)} (span : ∀ A : Op (Row τ), IsSelfAdjoint A →
      A ∈ Submodule.span ℝ (range o)) :
    ray reference ∈ Submodule.span ℝ (range (ClockDecode.rotate U o)) := by
  let A := ray (reference : ClockPackets.One σ)
  let X := U.conjStarAlgEquiv.symm A
  have h : IsSelfAdjoint X := by
    unfold IsSelfAdjoint X
    rw [← map_star,show star A = A from rayAdjoint _]
  have q (Y : Op (Row τ)) (mem : Y ∈ Submodule.span ℝ (range o)) : U.conjStarAlgEquiv Y ∈ Submodule.span ℝ (range (ClockDecode.rotate U o)) := by
    induction mem using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      exact Submodule.subset_span ⟨i,rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx =>
      rw [← Complex.coe_smul,map_smul,Complex.coe_smul]
      exact Submodule.smul_mem _ r hx
  simpa only [X,StarAlgEquiv.apply_symm_apply] using q X (span X h)

omit [DecidableEq σ] in
theorem stationary {o : ι → Op (Row σ)} {c : ι → ι → ι → ℝ}
    (ho : ∀ i, IsSelfAdjoint (o i)) (law : LieLaw o 1 c)
    {n : ℕ} {f : Test ι} {v : Row σ} (u : ∃ r : ℝ, rowH o n f v v = r • v) :
    velocity (scaled n c) f (point (coordinates o v)) = 0 := by
  obtain ⟨r,a⟩ := u
  ext i
  change SpinFourier.field f (scaled n c) (coordinates o v) i = 0
  rw [← lieField law]
  have w : ⟪v,rowH o n f v (o i v)⟫ = ⟪rowH o n f v v,o i v⟫ :=
    ((rowHermitian ho n f v).isSymmetric v (o i v)).symm
  change (⟪v, Complex.I • rowH o n f v (o i v) - o i (Complex.I • rowH o n f v v)⟫).re = 0
  rw [inner_sub_right,inner_smul_right,w,a,← Complex.coe_smul,map_smul,map_smul,
    inner_smul_right,inner_smul_right,inner_smul_left,Complex.conj_ofReal,sub_self]
  rfl

end Gravity.ClockReadout
