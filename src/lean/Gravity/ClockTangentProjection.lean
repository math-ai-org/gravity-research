module
public import Gravity.ClockUniformTangent

/-! Compare resolutions by applying the coarse smooth cutoff to a
finer perturbation, including its time derivative. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockTangent
open TorusModes TorusEmbedding TorusLegendre TorusConsistency
open TorusScheme TorusTail TorusTaylor Filter Set LegendreFlow
open scoped Topology ContDiff
variable (s : ℕ) (C : Coefficients) {U : ℝ → Phase} {T : Slab} {Z : ∀ m, ℝ → Modes m}
open TorusLimit Realization SpinRealization ClockHamilton
open scoped ComplexInnerProductSpace
attribute [local instance] InnerProductSpace.rclikeToReal
variable {profile : TorusScheme.Profile} [TorusScheme.Coding profile] {m : ℕ}
variable {k : ℕ} {x y : Phase}
open TorusDynamical TorusRealization
open TorusGradient (unit unitPos)

theorem embedInj (s m : ℕ) : Function.Injective (embed s m) := by
  intro x y e
  have h := normEmbed s m (x-y)
  rw [map_sub,e,sub_self,norm_zero] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

def projection (s m : ℕ) : Phase →L[ℝ] Modes m :=
  let p : Phase →ₗ[ℝ] Modes m :=
    { toFun := project s m
      map_add' := fun x y => embedInj s m (by rw [map_add,partialSum,partialSum,partialSum,map_add])
      map_smul' := fun a x => embedInj s m (by
        simp only [RingHom.id_apply,map_smul,partialSum]) }
  p.mkContinuous 1 (fun x => by
    rw [one_mul]
    refine (normEmbed s m (project s m x)).trans ?_
    rw [partialSum]
    exact ((hard m).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _)
      (liftContract (fun _ => contract _))))

def coarse (s m : ℕ) := (projection s m).comp (TorusModes.filter m)

theorem coarseImage (s m : ℕ) (x : Phase) :
    embed s m (coarse s m x) = TorusModes.filter m x :=
  (partialSum _ _ _).trans (support m x)

theorem plateau (hk : 2*m ≤ k) (x : Phase) :
    TorusModes.filter k (TorusModes.filter m x) = TorusModes.filter m x := by
  have f (u : H) : cut k (cut m u) = cut m u := by
    refine lp.ext (funext fun j => ?_)
    rw [cut,applyMul,cut,applyMul]
    by_cases hj : j ∈ low m
    · have h : ‖wave j‖ < 2*m := hj
      have a : (2:ℝ)*m ≤ k := by exact_mod_cast hk
      rw [pass (show 0 < k by exact_mod_cast (norm_nonneg _).trans_lt (h.trans_le a))
        (h.le.trans a),one_mul]
    · rw [stop hj,zero_mul,mul_zero]
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ H H).injective (Prod.ext (f x.fst) (f x.snd))

theorem inserted (hk : 2*m ≤ k) (x : Phase) :
    embed s k (project s k (TorusModes.filter m x)) = TorusModes.filter m x := by
  rw [partialSum,← plateau hk x,support]

def tangentOp (s : ℕ) (C : Coefficients) (m : ℕ) (z : Modes m) :=
  fderiv ℝ (vector (restricted (resolution s C) m)) z

theorem coarseLaw (hk : 2*m ≤ k) {z : Modes k}
    (hz : z ∈ domain (system s C) s k) (v : Modes k) (w : Modes m) :
    symplectic s (embed s m (coarse s m (embed s k (tangentOp s C k z v)))) (embed s m w) =
      hessian s C (filtered s k z) (filtered s k v) (filtered s m w) := by
  let a := project s k (filtered s m w)
  have e : embed s k a = filtered s m w := inserted s hk (embed s m w)
  have f : filtered s k a = filtered s m w := by
    change TorusModes.filter k (embed s k a) = _
    rw [e]
    exact plateau hk _
  rw [coarseImage,TorusEquation.adjoint]
  change symplectic s _ (filtered s m w) = _
  rw [← e,form,tangentOp,restrictedForm s C hz,f,e]
end Gravity.ClockTangent
