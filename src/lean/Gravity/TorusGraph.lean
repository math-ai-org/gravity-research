module
public import Gravity.TorusGradient
public import Gravity.TorusEquation
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! The principal matrices act on independent field, momentum and
derivative slots. Restrict the energy form only after applying them. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusGraph
open TorusModes TorusEmbedding TorusGradient SpatialEnergy
open scoped RealInnerProductSpace

abbrev Slot := Option (Option (Fin 3))
abbrev G := PiLp 2 (fun _ : Slot => H)

def block : Slot → Phase →L[ℝ] H
  | none => WithLp.sndL 2 ℝ H H
  | some none => (lower 1).comp (WithLp.fstL 2 ℝ H H)
  | some (some i) => (gradient i).comp (WithLp.fstL 2 ℝ H H)

def linear : Phase →ₗ[ℝ] G where
  toFun x := WithLp.toLp 2 fun a => block a x
  map_add' x y := PiLp.ext fun i => map_add (block i) x y
  map_smul' r x := PiLp.ext fun i => map_smul (block i) r x

theorem normGraph (x : Phase) : ‖linear x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2,Fintype.sum_option,Fintype.sum_option]
  change ‖x.snd‖^2 + (‖lower 1 x.fst‖^2 + ∑ i, ‖gradient i x.fst‖^2) = _
  rw [graph,add_comm]

def lift : Phase →L[ℝ] G :=
  linear.mkContinuous 1 (fun x => by rw [normGraph,one_mul])

theorem iso (x : Phase) : ‖lift x‖ = ‖x‖ := normGraph x

def diagonal (A : Op H) (small : ∀ x, ‖A x‖ ≤ ‖x‖) : Op G :=
  let B : G →ₗ[ℝ] G := {
    toFun := fun x => WithLp.toLp 2 fun i => A (x i)
    map_add' := fun x y => PiLp.ext fun i => map_add A (x i) (y i)
    map_smul' := fun r x => PiLp.ext fun i => map_smul A r (x i) }
  B.mkContinuous 1 fun x => by
    rw [one_mul]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (small (x i)) 2

def smooth (m : ℕ) := diagonal (cut m) (fun _ => contract _)

theorem smoothApply (m : ℕ) (x : G) (i : Slot) : smooth m x i = cut m (x i) := rfl

theorem contractive (m : ℕ) (x : G) : ‖smooth m x‖ ≤ ‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_le_sum fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (show ‖cut m (x i)‖ ≤ ‖x i‖ from contract _) 2

theorem selfAdjoint (m : ℕ) : Sym (smooth m) := by
  intro x y
  rw [PiLp.inner_apply,PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => symmetric m (x i) (y i)

theorem commute (m : ℕ) (x : Phase) : lift (TorusModes.filter m x) = smooth m (lift x) := by
  apply PiLp.ext
  rintro (_|(_|i))
  · rfl
  · exact TorusEquation.commute _ _ _ _
  · exact commutes _ _ _

def pull (A : Op G) : Op Phase := lift.adjoint.comp (A.comp lift)

theorem pullPair (A : Op G) (x y : Phase) : ⟪x,pull A y⟫ = ⟪lift x,A (lift y)⟫ := by
  rw [pull,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right]

theorem pullDerivative {A : ℝ → Op G} {R : Op G} {t : ℝ} (h : HasDerivAt A R t) :
    HasDerivAt (fun r => pull (A r)) (pull R) t := by
  let F := (ContinuousLinearMap.compL ℝ Phase G Phase lift.adjoint).comp
    ((ContinuousLinearMap.compL ℝ Phase G G).flip lift)
  exact F.hasFDerivAt.comp_hasDerivAt t h

def derivative (i : Fin 3) (m : ℕ) (x : G) : G :=
  WithLp.toLp 2 fun j => TorusGradient.derivative i m (x j)

theorem bound (i : Fin 3) (m : ℕ) (x : G) :
    ‖derivative i m x‖ ≤ 2*unit*m*‖x‖ := by
  have h := unitPos
  apply le_of_sq_le_sq _ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2,mul_pow,PiLp.norm_sq_eq_of_L2,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (gradientBound i m (x j)) 2

theorem ibp (i : Fin 3) (m : ℕ) (x y : G) :
    ⟪derivative i m x,y⟫ = -⟪x,derivative i m y⟫ := by
  rw [PiLp.inner_apply,PiLp.inner_apply,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => TorusGradient.byParts i m (x j) (y j)


/-- Use a second cutoff at twice the radius to differentiate a band-limited
input. It is identically one on the support of the first filter. This
gives an everywhere-defined skew operator for integration by parts. -/
theorem plateau (m : ℕ) (j : Label) : symbol (2*m) j * symbol m j = symbol m j := by
  by_cases h : j ∈ low m
  · have hh : ‖wave j‖ < ((2*m:ℕ):ℝ) := by push_cast; exact h
    have p : 0 < 2*m := by exact_mod_cast (norm_nonneg _).trans_lt hh
    rw [pass p hh.le,one_mul]
  · rw [stop h,mul_zero]

theorem exactOnBand (i : Fin 3) (m : ℕ) (x : G) :
    derivative i (2*m) (smooth m x) = derivative i m x := by
  refine PiLp.ext fun a => lp.ext (funext fun j => ?_)
  change TorusGradient.derivative i (2*m) (cut m (x a)) j =
    TorusGradient.derivative i m (x a) j
  rw [derivativeCoeff,derivativeCoeff,cut,applyMul,show symbol m (reverse j) = symbol m j
    from even m j,← mul_assoc,mul_assoc (component i j) _ (symbol m j),plateau]

theorem liftBound (m : ℕ) (x : Phase) :
    ‖smooth m (lift x)‖ ≤ ‖x‖ := (contractive m _).trans_eq (iso _)

theorem upper {b : ℝ} (A : Op G) (h : ‖A‖ ≤ b) (x : Phase) :
    energy (pull A) x ≤ b * ‖x‖^2 := by
  rw [energy,pullPair]
  refine (real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left (A.le_of_opNorm_le h _) (norm_nonneg _)).trans_eq ?_)
  rw [iso]
  ring
end Gravity.TorusGraph
