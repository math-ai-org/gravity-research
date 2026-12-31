module
public import Gravity.TorusModes
public import Gravity.SpinStandard

/-! The canonical symplectic inclusion uses unweighted real and imaginary
parts for the finite spin chart. The two Sobolev weights enter only when
passing to the Hilbert space of fields. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusEmbedding
open Filter Set TorusModes SpinContinuum
open scoped RealInnerProductSpace Topology

def extend (m : ℕ) (x : low m → ℝ) : H := ∑ i, lp.single 2 i.val (x i)

theorem get (m : ℕ) (x : low m → ℝ) (i : low m) : extend m x i.val = x i := by
  rw [extend,FunLike.coe_sum,Finset.sum_apply,Finset.sum_eq_single i]
  · exact lp.single_apply_self _ _ _
  · intro j _ ne
    exact lp.single_apply_ne _ _ _ (fun h => ne (Subtype.ext h.symm))
  · simp

theorem outside (m : ℕ) (x : low m → ℝ) (j : Label) (h : j ∉ low m) :
    extend m x j = 0 := by
  rw [extend,FunLike.coe_sum,Finset.sum_apply]
  exact Finset.sum_eq_zero fun i _ => lp.single_apply_ne _ _ _ (fun e => h (e.symm ▸ i.prop))

theorem extH (m : ℕ) {x y : H} (eq : ∀ i : low m, x i.val = y i.val)
    (out : ∀ j ∉ low m, x j = y j) : x = y := by
  refine lp.ext (funext fun j => ?_)
  by_cases h : j ∈ low m
  · exact eq ⟨j,h⟩
  · exact out j h

theorem dot (m : ℕ) (x : low m → ℝ) (y : H) :
    ⟪extend m x,y⟫ = ∑ i, x i * y i.val := by
  simp only [extend,sum_inner,lp.inner_single_left,Real.inner_apply]

theorem lowerExt (s m : ℕ) (x : low m → ℝ) :
    lower s (extend m x) = extend m (fun i => (factor s i.val)⁻¹ * x i) := by
  apply extH m
  · intro i
    rw [lower,applyMul,get,get]
  · intro j h
    rw [lower,applyMul,outside _ _ _ h,outside _ _ _ h,mul_zero]

def embed (s m : ℕ) : Modes m →L[ℝ] Phase :=
  let A : Modes m →ₗ[ℝ] Phase := {
    toFun := fun z => WithLp.toLp 2 (extend m (fun i => factor (s+1) i.val * (z i).re),
      extend m (fun i => factor s i.val * (z i).im))
    map_add' := by
      intro z w
      apply (WithLp.prodContinuousLinearEquiv 2 ℝ H H).injective
      apply Prod.ext
      all_goals
        apply extH m
        · intro i; simp [get,mul_add]
        · intro j h; simp [outside _ _ j h]
    map_smul' := by
      intro r z
      apply (WithLp.prodContinuousLinearEquiv 2 ℝ H H).injective
      apply Prod.ext
      all_goals
        apply extH m
        · intro i; simp [get,mul_left_comm]
        · intro j h; simp [outside _ _ j h] }
  A.toContinuousLinearMap

theorem pairExt (s m : ℕ) (x y : low m → ℝ) :
    pair s (extend m (fun i => factor s i.val * x i))
      (lower 1 (extend m (fun i => factor (s+1) i.val * y i))) = ∑ i, x i * y i := by
  rw [pair,ContinuousLinearMap.comp_apply,innerSL_apply_apply,lowerExt,lowerExt,dot]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [get]
  have h := pos s i.val
  have hw := oneWeight i.val
  have nz : 0 < weight i.val := zero_lt_one.trans_le hw
  unfold factor at *
  rw [pow_mul',pow_succ,pow_one]
  field_simp
  ring

theorem form (s m : ℕ) (z w : Modes m) :
    symplectic s (embed s m z) (embed s m w) = (inner ℂ z w).im := by
  change pair s (extend m (fun i => factor s i.val * (w i).im))
    (lower 1 (extend m (fun i => factor (s+1) i.val * (z i).re))) -
    pair s (extend m (fun i => factor s i.val * (z i).im))
      (lower 1 (extend m (fun i => factor (s+1) i.val * (w i).re))) = _
  rw [pairExt,pairExt,← Finset.sum_sub_distrib,PiLp.inner_apply,Complex.im_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [RCLike.inner_apply,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring

theorem normEmbed (s m : ℕ) (z : Modes m) : ‖z‖ ≤ ‖embed s m z‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq,WithLp.prod_norm_sq_eq_of_L2,← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq]
  let x : low m → ℝ := fun i => factor (s+1) i.val * (z i).re
  let y : low m → ℝ := fun i => factor s i.val * (z i).im
  change _ ≤ ⟪extend m x,extend m x⟫ + ⟪extend m y,extend m y⟫
  rw [dot,dot,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [get,get,Complex.sq_norm,Complex.normSq_apply]
  have aux (r : ℕ) (a : ℝ) : a*a ≤ factor r i.val*a*(factor r i.val*a) := by
    rw [← sq,← sq,mul_pow]
    exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (oneFactor _ _))
  exact add_le_add (aux _ _) (aux _ _)


open Classical in
def mask (m : ℕ) (j : Label) : ℝ := if j ∈ low m then 1 else 0

theorem maskBound (m : ℕ) (j : Label) : |mask m j| ≤ 1 := by
  unfold mask
  split <;> norm_num

def hard (m : ℕ) := liftOp (multiplier (mask m) (maskBound m))

theorem hardApprox (x : Phase) : Tendsto (fun m => hard m x) atTop (𝓝 x) := by
  refine liftApprox (A := fun m => multiplier (mask m) (maskBound m))
    (converges maskBound (fun j => ?_)) x
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop ‖wave j‖)]
    with m hm
  have h : j ∈ low m := show ‖wave j‖ < 2 * (m:ℝ) by linarith [norm_nonneg (wave j)]
  simp [mask,h]

def project (s m : ℕ) (x : Phase) : Modes m :=
  WithLp.toLp 2 fun i => ⟨x.fst i.val / factor (s+1) i.val, x.snd i.val / factor s i.val⟩

theorem extendDiv (r m : ℕ) (x : H) :
    extend m (fun i => factor r i.val * (x i.val / factor r i.val)) =
      multiplier (mask m) (maskBound m) x := by
  apply extH m
  · intro i
    rw [get,applyMul,mask,ite_eq_left i.prop,one_mul,mul_div_cancel₀ _ (pos _ _).ne']
  · intro j hj
    simp [outside _ _ j hj,applyMul,mask,hj]

theorem partialSum (s m : ℕ) (x : Phase) : embed s m (project s m x) = hard m x := by
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ H H).injective
  exact Prod.ext (extendDiv (s+1) m x.fst) (extendDiv s m x.snd)

theorem seed (s : ℕ) (x : Phase) :
    Tendsto (fun m => embed s m (project s m x)) atTop (𝓝 x) := by
  simpa only [partialSum] using hardApprox x

theorem absorption (m : ℕ) (x : Phase) :
    TorusModes.filter m (hard m x) = TorusModes.filter m x := by
  have h (u : H) : cut m (multiplier (mask m) (maskBound m) u) = cut m u := by
    refine lp.ext (funext fun j => ?_)
    by_cases hj : j ∈ low m
    · simp [cut,applyMul,mask,hj]
    · simp [cut,applyMul,stop hj]
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ H H).injective
  exact Prod.ext (h x.fst) (h x.snd)
end Gravity.TorusEmbedding
