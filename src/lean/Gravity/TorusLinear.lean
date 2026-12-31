module
public import Gravity.TorusTaylor

/-! First-order form of the unfiltered Hamiltonian Hessian. The
principal part and the order-zero term are evaluated only along the
reference. No finite path occurs in the linearization. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusLinear
open TorusModes TorusEmbedding TorusLegendre TorusConsistency TorusLimit
open TorusScheme TorusEquation TorusStability TorusGraph TorusTaylor LegendreFlow
open Realization Filter Set SpatialEnergy
open scoped Topology ContDiff RealInnerProductSpace

variable (s : ℕ) (C : Coefficients) {m : ℕ}

theorem represent {x : Phase} (reg : project s m x ∈ domain (system s C) s m) :
    ∃ u : Modes m, embed s m u = rhs s C m x ∧
      ∀ a, symplectic s (embed s m u) (embed s m a) =
        dH s C (TorusModes.filter m x) (filtered s m a) := by
  obtain ⟨J,solve⟩ := Continuation.solve
    (SpinStandard.chart (κ := low m) (rowPos m)) (embed s m) (symplectic s)
    (fun u w => (form _ _ _ _).symm)
  let z := project s m x
  let u := J (fderiv ℝ (energy (system s C) ∘ filtered s m) z)
  have ham : ∀ w, (inner ℂ u w).im =
      fderiv ℝ (energy (system s C) ∘ filtered s m) z w := solve _
  have e : filtered s m z = TorusModes.filter m x := by
    rw [TorusScheme.filtered,ContinuousLinearMap.comp_apply,
      show z = project s m x from rfl,partialSum,absorption]
  refine ⟨u,?_,fun a => ?_⟩
  · rw [equation s (velocity C) (action s C) reg ham]
    simp only [rhs,drift,partialSum,absorption]
  have sm : ContDiffAt ℝ ∞ (energy (system s C)) (filtered s m z) ∧
      Regular (system s C) (filtered s m z) :=
    interior_subset (TorusScheme.inside _ _ reg.2)
  have chain := (sm.1.differentiableAt (by simp)).hasFDerivAt.comp z (filtered s m).hasFDerivAt
  have h := ham a
  change (inner ℂ u a).im = fderiv ℝ (energy (system s C) ∘ filtered s m) z a at h
  rw [form,h,chain.fderiv,ContinuousLinearMap.comp_apply,e]
  rfl

theorem compare {x y v : Phase}
    (hx : project s m x ∈ domain (system s C) s m)
    (hy : project s m y ∈ domain (system s C) s m)
    (law : ∀ w, symplectic s v w = hessian s C y (TorusModes.filter m (x-y)) w) :
    ‖rhs s C m x - rhs s C m y - TorusModes.filter m v‖ ≤
      TorusConsistency.cost s m ^ 2 * ‖diff s C m x y‖ := by
  obtain ⟨a,ea,ha⟩ := represent s C hx
  obtain ⟨b,eb,hb⟩ := represent s C hy
  let d := project s m (TorusModes.filter m v)
  have ed : embed s m d = TorusModes.filter m v := (partialSum _ _ _).trans (support m v)
  rw [← ea,← eb,← ed,← map_sub,← map_sub]
  apply dual
  intro w
  rw [map_sub,map_sub,map_sub,map_sub,ed]
  change symplectic s (embed s m a) (embed s m w) - symplectic s (embed s m b) (embed s m w) -
    symplectic s (TorusModes.filter m v) (embed s m w) = _
  rw [ha,hb,TorusEquation.adjoint,law]
  rfl

def Gradients (x : Phase) (d : Fin 3 → G) :=
  ∀ i a j, d i a j = TorusGradient.component i j * lift x a (TorusGradient.reverse j)

theorem gradients (m : ℕ) (x : Phase) :
    Gradients (TorusModes.filter m x) (fun i => derivative i m (lift x)) := by
  intro i a j
  rw [TorusGraph.commute,smoothApply]
  change TorusGradient.derivative i m (lift x a) j = _
  rw [TorusGradient.derivativeCoeff,cut,applyMul,
    show symbol m (TorusGradient.reverse j) = symbol m j from TorusModes.even m j,mul_assoc]

/-- Identity for the continuum principal symbol. The first line
specifies the Hamiltonian derivative weakly against arbitrary probes.
The second is a decomposition of that derivative, before truncation. -/
def HessianForm (y : Phase) (A : Fin 3 → Op G) (R : Op G) :=
  ∀ h d, Gradients h d →
    ∃ v : Phase, (∀ w, symplectic s v w = hessian s C y h w) ∧
      lift v = (∑ i, A i (d i)) + R (lift h)

def leading (A : Fin 3 → Op G) (m : ℕ) (x : Phase) :=
  ∑ i, smooth m (A i (derivative i m (lift x)))

theorem nonlinear {x y : Phase} {A : Fin 3 → Op G} {R : Op G} {b : ℝ}
    (hx : project s m x ∈ domain (system s C) s m)
    (hy : project s m y ∈ domain (system s C) s m)
    (form : HessianForm s C y A R) (op : ‖R‖ + 1 ≤ b)
    (small : TorusConsistency.cost s m ^ 2 * ‖diff s C m x y‖ ≤ ‖x-y‖) :
    ‖lift (rhs s C m x - rhs s C m y) - leading A m (x-y)‖ ≤ b * ‖x-y‖ := by
  obtain ⟨v,law,e⟩ := form _ _ (gradients m (x-y))
  have h := (compare s C hx hy law).trans small
  refine (norm_sub_le_norm_sub_add_norm_sub _ (lift (TorusModes.filter m v)) _).trans ?_
  rw [← map_sub,iso,TorusGraph.commute,e,map_add,map_sum,leading,add_sub_cancel_left]
  have filt : ‖lift (TorusModes.filter m (x-y))‖ ≤ ‖x-y‖ := by
    rw [TorusGraph.commute]; exact liftBound _ _
  have lower := (contractive m (R (lift (TorusModes.filter m (x-y))))).trans
    ((R.le_opNorm _).trans (mul_le_mul_of_nonneg_left filt (norm_nonneg _)))
  refine (add_le_add h lower).trans ?_
  rw [add_comm,← add_one_mul]
  exact mul_le_mul_of_nonneg_right op (norm_nonneg _)

end Gravity.TorusLinear
