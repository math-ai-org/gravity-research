module
public import Gravity.TorusStability

/-! Symmetrization of the common wave system of Appendix B. Lapse, shift
and inverse spatial metric can be operators on the Fourier coefficients.
The shift must commute with the inverse metric, as it does for scalar
multiplication operators. No positivity of the action Hessian is used. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusWave
open TorusModes TorusGraph SpatialEnergy
open scoped RealInnerProductSpace

abbrev Axis := Fin 3
def d (i : Axis) : Slot := some (some i)
abbrev J := G ≃L[ℝ] G

structure Fields where
  lapse : Op H
  shift : Axis → Op H
  q : Axis → Axis → Op H
  jac : J

variable (W : Fields)

def slot (a : Slot) : G →L[ℝ] H := PiLp.proj 2 _ a

def blocks (B : Slot → G →L[ℝ] H) : Op G :=
  let A : G →ₗ[ℝ] G := {
    toFun := fun x => WithLp.toLp 2 fun i => B i x
    map_add' := fun _ _ => PiLp.ext fun i => map_add (B i) _ _
    map_smul' := fun _ _ => PiLp.ext fun i => map_smul (B i) _ _ }
  { A with cont := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => (B i).continuous) }

def raise (i : Axis) : G →L[ℝ] H := ∑ j, (W.q i j).comp (slot (d j))

theorem raiseValue (i : Axis) (x : G) :
    raise W i x = ∑ j, W.q i j (x (d j)) := by
  rw [raise,FunLike.coe_sum,Finset.sum_apply]
  rfl

def energyBlock : Op G := blocks fun a => match a with
  | none => slot none
  | some none => slot (some none)
  | some (some i) => raise W i

def normal (i : Axis) : Op G := blocks fun a => match a with
  | none => (W.shift i).comp (slot none) + W.lapse.comp (raise W i)
  | some none => 0
  | some (some j) => (W.shift i).comp (slot (d j)) +
    if j = i then W.lapse.comp (slot none) else 0

def metric (k : ℝ) : Op G :=
  k • W.jac.toContinuousLinearMap.adjoint.comp (energyBlock W |>.comp W.jac.toContinuousLinearMap)

def principal (i : Axis) : Op G :=
  W.jac.symm.toContinuousLinearMap.comp ((normal W i).comp W.jac.toContinuousLinearMap)

structure Regular (k ell : ℝ) : Prop where
  pos : 0 < ell
  le : ell ≤ 1
  scale : 0 ≤ k
  inverse : ‖W.jac.symm.toContinuousLinearMap‖ ^ 2 ≤ k * ell
  lapse : Sym W.lapse
  shift : ∀ i, Sym (W.shift i)
  symmetric : ∀ i j u v, ⟪W.q i j u,v⟫ = ⟪u,W.q j i v⟫
  commute : ∀ i j l v, W.shift i (W.q j l v) = W.q j l (W.shift i v)
  lower : ∀ u : Axis → H, ell * ∑ i, ‖u i‖^2 ≤ ∑ i, ⟪u i,∑ j, W.q i j (u j)⟫

variable {k ell : ℝ}

theorem blockPair (x y : G) :
    ⟪x,energyBlock W y⟫ =
      ⟪x none,y none⟫ + (⟪x (some none),y (some none)⟫ + ∑ i, ⟪x (d i),raise W i y⟫) := by
  rw [PiLp.inner_apply,Fintype.sum_option,Fintype.sum_option]
  rfl

theorem blockSym (p : Regular W k ell) : Sym (energyBlock W) := by
  intro x y
  rw [real_inner_comm,blockPair,blockPair,real_inner_comm (y none),real_inner_comm (y (some none))]
  congr 2
  simp only [raiseValue,inner_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_comm,p.symmetric]

theorem blockLower (p : Regular W k ell) (x : G) :
    ell * ‖x‖^2 ≤ ⟪x,energyBlock W x⟫ := by
  rw [blockPair,PiLp.norm_sq_eq_of_L2,Fintype.sum_option,Fintype.sum_option,mul_add,mul_add,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  refine add_le_add (mul_le_of_le_one_left (sq_nonneg _) p.le)
    (add_le_add (mul_le_of_le_one_left (sq_nonneg _) p.le) ?_)
  simp only [raiseValue]
  exact p.lower (fun i => x (d i))

theorem flux (i : Axis) (x y : G) :
    ⟪normal W i x,energyBlock W y⟫ =
      ⟪W.shift i (x none),y none⟫ + ⟪W.lapse (raise W i x),y none⟫ +
        ((∑ j, ⟪W.shift i (x (d j)),raise W j y⟫) + ⟪W.lapse (x none),raise W i y⟫) := by
  rw [blockPair]
  change ⟪W.shift i (x none) + W.lapse (raise W i x),y none⟫ + (⟪(0:H),y (some none)⟫ +
    ∑ j, ⟪W.shift i (x (d j)) +
      (if j = i then W.lapse.comp (slot none) else (0:G →L[ℝ] H)) x,raise W j y⟫) = _
  simp only [inner_add_left,inner_zero_left,zero_add,Finset.sum_add_distrib]
  congr 2
  rw [Finset.sum_eq_single i]
  · simp; rfl
  · intro j _ ne
    simp [ne]
  · simp

theorem shiftSym (p : Regular W k ell) (i : Axis) (x y : G) :
    ∑ j, ⟪W.shift i (x (d j)),raise W j y⟫ =
      ∑ j, ⟪W.shift i (y (d j)),raise W j x⟫ := by
  simp only [raiseValue,inner_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  rw [p.shift i,p.commute,← p.symmetric,real_inner_comm]

theorem normalSym (p : Regular W k ell) (i : Axis) : Sym (energyBlock W * normal W i) := by
  intro x y
  change ⟪energyBlock W (normal W i x),y⟫ = ⟪x,energyBlock W (normal W i y)⟫
  rw [blockSym W p,real_inner_comm _ x,blockSym W p,flux,flux,shiftSym W p i x y,
    p.shift i,p.lapse (raise W i x),p.lapse (x none),real_inner_comm (W.shift i _) (x none),
    real_inner_comm _ (raise W i x),real_inner_comm (W.lapse _) (x none)]
  ring

theorem metricPair (k : ℝ) (x y : G) :
    ⟪x,metric W k y⟫ = k * ⟪W.jac x,energyBlock W (W.jac y)⟫ := by
  change ⟪x,k • W.jac.toContinuousLinearMap.adjoint (energyBlock W (W.jac y))⟫ = _
  rw [real_inner_smul_right,ContinuousLinearMap.adjoint_inner_right]
  rfl

theorem positive (p : Regular W k ell) (x : G) : ‖x‖^2 ≤ energy (metric W k) x := by
  rw [energy,metricPair]
  have e := W.jac.symm.toContinuousLinearMap.le_opNorm (W.jac x)
  change ‖W.jac.symm (W.jac x)‖ ≤ _ at e
  rw [W.jac.symm_apply_apply] at e
  refine (pow_le_pow_left₀ (norm_nonneg _) e 2).trans ?_
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_right p.inverse (sq_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (blockLower W p _) p.scale

theorem symmetric (p : Regular W k ell) : Sym (metric W k) := by
  intro x y
  rw [real_inner_comm,metricPair,metricPair,← blockSym W p,real_inner_comm]

theorem principalSym (p : Regular W k ell) (i : Axis) :
    Sym (metric W k * principal W i) := by
  have eq (x : G) : W.jac (principal W i x) = normal W i (W.jac x) :=
    W.jac.apply_symm_apply _
  intro x y
  change ⟪metric W k (principal W i x),y⟫ = ⟪x,metric W k (principal W i y)⟫
  rw [real_inner_comm,metricPair,metricPair,eq,eq,real_inner_comm _ (W.jac y)]
  exact congrArg (k * ·) (normalSym W p i (W.jac x) (W.jac y))

end Gravity.TorusWave
