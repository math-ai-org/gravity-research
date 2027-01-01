module
public import Gravity.ClockResponse

/-! The rate channel is the negative time derivative of the pulled
clock vector. The backward linearization contributes one of the two
terms in the commutator. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockHamilton
open TorusModes SpinChart SpinRealization Filter Set Topology
open scoped ComplexInnerProductSpace ContDiff
attribute [local instance] InnerProductSpace.rclikeToReal
variable {m : ℕ} {R : Set (Modes m)} {H : Modes m → ℝ}
  {T : Slab} {Z : ℝ → Modes m}
open ClockLinearODE ClockPhaseSpace
variable {profile : TorusScheme.Profile} [TorusScheme.Coding profile]

theorem injection (n : ℕ) : Function.Injective (ClockPhaseSpace.lift n) := by
  intro x y e
  have cancel (l : ℕ) {x y : H} (b : includeReal (lower l x) = includeReal (lower l y)) :
      x = y := by
    refine lp.ext (funext fun j => ?_)
    have q : (((factor l j)⁻¹ * x j : ℝ) : ℂ) = (((factor l j)⁻¹ * y j : ℝ) : ℂ) :=
      congrArg (fun v : L => v j) b
    exact mul_left_cancel₀ (inv_ne_zero (pos l j).ne') (Complex.ofReal_injective q)
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ H H).injective (Prod.ext (cancel 1 (congrArg (fun v : Space => v.fst) e))
    (cancel (2*n) (congrArg (fun v : Space => v.snd) e)))

theorem clockRate {C G : Modes m → ℝ}
    (reg : SmoothNear R H) (sol : Trajectory (TorusScheme.chart m) R H Z T)
    (rc : SmoothNear R C) (rg : SmoothNear R G) (c : C = 0) {t : ℝ} (ht : t ∈ T.closed) :
    HasDerivAt (toSpace m ∘ pulled (propagator reg sol) (vector G))
      (-(response reg sol rc rg).val t) t := by
  have d := ((smooth rg (sol t ht).1).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t
    (velocity sol ht)
  have a := (propagator reg sol).pull (X := vector G ∘ Z)
    (dX := fun r => fderiv ℝ (vector G) (Z r) (vector H (Z r))) ht d
  have z : vector C (Z t) = 0 := by simp [vector,c]
  convert! (toSpace m).hasFDerivAt.comp_hasDerivAt t a using 1
  simp only [response,Function.comp_apply,pulled,source,ClockLie.pulse,ClockLie.commutator,z,
    zero_add,linearization,← map_neg,neg_sub]

end Gravity.ClockHamilton
