module
public import Gravity.ClockProduct

/-! The union bound for the pure row projector. No independence of
rows inside one copy is assumed. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockReadout
open SpinWave SpinFourier SpinRows Set Filter Topology ClockSymbol
open scoped ComplexInnerProductSpace ComplexConjugate

variable {σ ι : Type} [Fintype σ] {N : ℕ}

def ray (v : Row σ) : Op (Row σ) := (innerSL ℂ v).smulRight v

theorem rayApply (v w : Row σ) : ray v w = ⟪v,w⟫ • v := rfl

theorem rayAdjoint (v : Row σ) : IsSelfAdjoint (ray v) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro x y
  change ⟪ray v x, y⟫ = ⟪x,ray v y⟫
  rw [rayApply,rayApply,inner_smul_left,inner_smul_right,inner_conj_symm,mul_comm]

theorem rayIdem {v : Row σ} (hv : ‖v‖ = 1) : ray v * ray v = ray v := by
  apply ContinuousLinearMap.ext
  intro w
  change ray v (ray v w) = ray v w
  rw [rayApply,rayApply,inner_smul_right,inner_self_eq_norm_sq_to_K,hv]
  simp

theorem loss {P : Op (Row σ)} (a : IsSelfAdjoint P) (id : P*P = P) (w : Row σ) :
    ‖w‖^2 - ‖P w‖^2 = ‖w - P w‖^2 := by
  have h : ⟪P w,w - P w⟫ = 0 := by
    refine (a.isSymmetric w _).trans ?_
    change ⟪w, P (w-P w)⟫ = 0
    rw [map_sub,show P (P w) = P w from DFunLike.congr_fun id w,sub_self,
      inner_zero_right]
  have t := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h
  rw [add_sub_cancel] at t
  simp only [← pow_two] at t
  linarith

theorem siteComm {s : Finset (Fin N)} {i : Fin N} (hi : i ∉ s) {P : Op (Row σ)}
    {F : Op (Many σ N)}
    (act : ∀ r, F (tensor r) = tensor (fun k => if k ∈ s then P (r k) else r k)) :
    site i P * F = F * site i P := by
  apply tensorExt
  intro r
  change site i P (F (tensor r)) = F (site i P (tensor r))
  rw [act,siteTensor,siteTensor,act]
  apply congrArg tensor
  funext k
  by_cases e : k = i
  · subst k; simp [hi]
  simp [e]

variable [Nonempty σ]

theorem finiteLoss {v : Row σ} (hv : ‖v‖ = 1) (s : Finset (Fin N)) :
    ∃ F : Op (Many σ N),
      (∀ r, F (tensor r) = tensor (fun k => if k ∈ s then ray v (r k) else r k)) ∧
      (∀ w, ‖F w‖ ≤ ‖w‖) ∧
      ∀ w, ‖w‖^2 - ‖F w‖^2 ≤ ∑ i ∈ s, ‖w - site i (ray v) w‖^2 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by simp,by simp,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨F,act,bound,prev⟩ := ih
    let P := site i (ray v)
    have h := siteComm hi act
    have a : IsSelfAdjoint P := siteHermitian _ (rayAdjoint v)
    have id : P*P = P := by unfold P; rw [← siteMul,rayIdem hv]
    refine ⟨P*F,?_,?_,?_⟩
    · intro r
      change site i _ (F (tensor r)) = _
      rw [act,siteTensor]
      apply congrArg tensor
      funext k
      by_cases e : k = i
      · subst k; simp [hi]
      simp [e]
    · intro w
      change ‖P (F w)‖ ≤ ‖w‖
      apply le_trans _ (bound w)
      apply le_of_sq_le_sq _ (norm_nonneg _)
      linarith [loss a id (F w),sq_nonneg ‖F w - P (F w)‖]
    intro w
    rw [Finset.sum_insert hi]
    change ‖w‖^2 - ‖P (F w)‖^2 ≤ ‖w-P w‖^2 + _
    have d := loss a id (F w)
    rw [show P (F w) = F (P w) from DFunLike.congr_fun h w,← map_sub] at d
    rw [show P (F w) = F (P w) from DFunLike.congr_fun h w]
    linarith [prev w,pow_le_pow_left₀ (norm_nonneg _) (bound (w-P w)) 2]

theorem blockLoss {v : Row σ} (hv : ‖v‖ = 1) {q : Many σ N} (hq : ‖q‖ = 1) :
    defect (power v N) q ≤ ∑ i, ‖q - site i (ray v) q‖^2 := by
  obtain ⟨F,act,_,h⟩ := finiteLoss hv (Finset.univ : Finset (Fin N))
  have eq : F = ray (power v N) := by
    apply tensorExt
    intro r
    rw [act,rayApply,power,factor]
    refine PiLp.ext fun w => ?_
    simp [tensor,rayApply,Finset.prod_mul_distrib]
  have d := h q
  rw [eq,rayApply,norm_smul,normalized hv,hq,mul_one,one_pow] at d
  exact d

end Gravity.ClockReadout
