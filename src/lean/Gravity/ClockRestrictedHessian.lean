module
public import Gravity.ClockHamiltonForm
public import Gravity.TorusFrozen

/-! Second variation of the actual restricted Hamiltonian. Both arguments
carry the cutoff. No assumption on the derivative of the finite flow is used. -/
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

theorem restrictedForm {z : Modes m} (hz : z ∈ domain (system s C) s m) (x y : Modes m) :
    ⟪fderiv ℝ (vector (restricted (resolution s C) m)) z x,y⟫.im =
      TorusTaylor.hessian s C (filtered s m z) (filtered s m x) (filtered s m y) := by
  let P := filtered s m
  let E := energy (system s C)
  have reg : ContDiffAt ℝ ∞ E (P z) ∧ Regular (system s C) (P z) :=
    interior_subset (TorusScheme.inside _ _ hz.2)
  have he : ContDiffAt ℝ 2 (E ∘ P) z := (reg.1.of_le (by simp)).comp z P.contDiff.contDiffAt
  rw [ClockHamilton.hessian (show ContDiffAt ℝ 2 (restricted (resolution s C) m) z from he)]
  let L := (ContinuousLinearMap.compL ℝ (Modes m) Phase ℝ).flip P
  have dg : DifferentiableAt ℝ (dH s C) (P z) :=
    (reg.1.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have chain := L.hasFDerivAt.comp z (dg.hasFDerivAt.comp z P.hasFDerivAt)
  have eq : fderiv ℝ (E ∘ P) =ᶠ[𝓝 z] L ∘ (dH s C ∘ P) := by
    have a : P z ∈ region (system s C) := TorusScheme.inside _ _ hz.2
    filter_upwards [P.continuous.continuousAt (isOpen_interior.mem_nhds a)] with p hp
    have h : ContDiffAt ℝ ∞ E (P p) ∧ Regular (system s C) (P p) := interior_subset hp
    exact ((h.1.differentiableAt (by simp)).hasFDerivAt.comp p P.hasFDerivAt).fderiv
  change fderiv ℝ (fderiv ℝ (E ∘ P)) z x y = _
  rw [(chain.congr_of_eventuallyEq eq).fderiv]
  rfl

theorem restrictedDiff {z : Modes m} {u v : Phase}
    (hz : z ∈ domain (system s C) s m) (x : Modes m)
    (law : ∀ w, symplectic s v w = TorusTaylor.hessian s C u (filtered s m x) w) :
    ‖embed s m (fderiv ℝ (vector (restricted (resolution s C) m)) z x) -
        TorusModes.filter m v‖ ≤
      cost s m ^ 2 * ‖TorusTaylor.hessian s C (filtered s m z) - TorusTaylor.hessian s C u‖ *
        ‖embed s m x‖ := by
  let a := fderiv ℝ (vector (restricted (resolution s C) m)) z x
  let d := project s m (TorusModes.filter m v)
  have ed : embed s m d = TorusModes.filter m v := (partialSum _ _ _).trans (support m v)
  let D := TorusTaylor.hessian s C (filtered s m z) - TorusTaylor.hessian s C u
  have k : ‖filtered s m x‖ ≤ ‖embed s m x‖ := by
    simpa only [map_zero,dist_zero_right] using! nonexpansive m (embed s m x) 0
  rw [← ed,← map_sub,mul_assoc]
  refine (dual (D (filtered s m x)) (a-d) ?_).trans (mul_le_mul_of_nonneg_left
    ((D.le_opNorm _).trans (mul_le_mul_of_nonneg_left k (norm_nonneg _))) (sq_nonneg _))
  intro w
  rw [map_sub,map_sub,ed]
  change symplectic s (embed s m a) (embed s m w) -
    symplectic s (TorusModes.filter m v) (embed s m w) = _
  rw [TorusEquation.adjoint,law,form]
  rw [show ⟪a,w⟫.im = _ from restrictedForm s C hz x w]
  rfl
end Gravity.ClockTangent
