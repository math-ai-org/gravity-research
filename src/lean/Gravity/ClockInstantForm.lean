module
public import Gravity.ClockInstantEstimate

/-! Recover the actual phase derivative from its weak Hamilton equation. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockApprox.Initial
open TorusModes TorusLegendre TorusScheme TorusTail
open TorusParseval (K Torus)
open TorusDynamical (lift)
open TorusSpacetime (Field)
open TorusFromData (Evolution)
open TorusCauchy (Data)
open TorusConcrete (model)
open TorusCauchyLimit (coupling)
open HarmonicJets (Index)
open ClockSource (rate gauge adm)
open SpatialEnergy (Op)
open Filter Set Topology LegendreFlow
open scoped ContDiff
variable {s n : ℕ} {B g t : ℝ} {T S : Slab} {I : Set ℝ} {C : Coefficients}
  {L : ℕ → ℝ → Op Phase} {U V W : ℝ → Phase} {D : Data} {R : Field}

theorem component (s : ℕ) (x y : H) :
    TorusModes.pair s x (lower 1 y) = TorusModes.pair 0 (lower s x) (lower 1 (lower s y)) := by
  unfold TorusModes.pair
  simp only [ContinuousLinearMap.comp_apply,innerSL_apply_apply,mul_zero,
    TorusSynthesis.lowerZero]
  rw [TorusBessel.add 1 s, add_comm 1 s, ← TorusBessel.add, ← ClockSource.move s,
    TorusBessel.add, two_mul]

theorem down (s : ℕ) (x y : Phase) :
    symplectic 0 (smoother s x) (smoother s y) = symplectic s x y := by
  change TorusModes.pair 0 (lower s y.snd) (lower 1 (lower s x.fst)) -
    TorusModes.pair 0 (lower s x.snd) (lower 1 (lower s y.fst)) =
    TorusModes.pair s y.snd (lower 1 x.fst) - TorusModes.pair s x.snd (lower 1 y.fst)
  rw [component s,component s]

theorem unique {x y : Phase} (a : ∀ w, symplectic s x w = symplectic s y w) : x = y := by
  have b (q p : H) : TorusModes.pair s p (lower 1 x.fst) - TorusModes.pair s x.snd (lower 1 q) =
      TorusModes.pair s p (lower 1 y.fst) - TorusModes.pair s y.snd (lower 1 q) :=
    a (WithLp.toLp 2 (q,p))
  refine (WithLp.prodContinuousLinearEquiv 2 ℝ H H).injective (Prod.ext (TorusBessel.injective 1
    (separates s _ _ (fun p => by simpa using b 0 p))) ?_)
  apply TorusBessel.injective (2*s)
  apply TorusLagrangian.separates 1
  intro q
  have e : TorusModes.pair s x.snd (lower 1 q) = TorusModes.pair s y.snd (lower 1 q) := by
    simpa using b q 0
  simp only [TorusModes.pair, ContinuousLinearMap.comp_apply,innerSL_apply_apply] at e
  exact e

theorem symmetric {x : Phase} (hx : x ∈ region (system s C)) (y z : Phase) :
    TorusTaylor.hessian s C x y z = TorusTaylor.hessian s C x z y := by
  have reg : ContDiffAt ℝ ∞ (energy (system s C)) x ∧ LegendreFlow.Regular (system s C) x :=
    interior_subset hx
  exact reg.1.isSymmSndFDerivAt (by simp) y z

end Gravity.ClockApprox.Initial
