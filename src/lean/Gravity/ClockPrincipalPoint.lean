module
public import Gravity.ClockPrincipalInertia

/-! Test against compact velocities of the form ζ²w and localize the
whole weak identity, without assuming a pointwise kinetic balance. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff
open Jet (smooth adjoint partialGrad partialHess evaluate)
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {b : Patch → B} {v : Patch → X} {P : B → ℝ} {J : Prolongation B}
  {N M : Patch → ℝ}
variable [FiniteDimensional ℝ B] {H : B → X → ℝ} {z : B}

omit [FiniteDimensional ℝ B] in
theorem symbolContinuous (A : Symbol) (n : smooth N) (m : smooth M) (d : ContDiff ℝ ∞ v) :
    Continuous (A.response v N M) := by
  have y (i : I) := Geometry.smoothY n m i
  have h (a : Fin 7) (i : I) : Continuous (traceDrift (A.L a) (A.Q a) i) :=
    (continuous_const.mul (continuous_finsetSum _ fun j _ => (Jet.pd (A.q a i j) j).continuous)).sub
      (A.l a i).continuous
  have t (a : Fin 7) : Continuous (transport (A.L a) (A.Q a) (Y N M)) :=
    continuous_finsetSum _ fun i _ => (continuous_finsetSum _ fun j _ =>
      (A.q a i j).continuous.mul (Jet.pd (y i) j).continuous).add ((h a i).mul (y i).continuous)
  exact continuous_finsetSum _ fun a _ => (t a).mul (contDiff_pi.mp d a).continuous

namespace SectionData
variable (q : SectionData B) {A : Symbol}

theorem atPoint (law : q.reads H) (bg : ∀ x, ∀ᶠ y in 𝓝 (q.b x), Regular H y ∧ H y 0 = -P y)
    (dp : ∀ x, DifferentiableAt ℝ P (q.b x)) (a : A.represents q.J P q.b)
    (n : test q.O N) (m : test q.O M) (x : Patch) (w : X) :
    inertia H (q.b x) w (q.g.shift N M x) = A.response (fun _ => w) N M x := by
  let R := q.g.shift N M
  let F := fun p => fderiv ℝ (quadratic H) (q.b p,w) (0,R p)
  have r : ContDiff ℝ ∞ R := q.g.smoothShift n.1 m.1
  have k (p : Patch) := q.regular law p
  have df : Continuous (fun p => fderiv ℝ (quadratic H) (q.b p,w)) :=
    continuous_iff_continuousAt.mpr fun p =>
      ((regularQuadratic (k p) w).continuousAt_fderiv (by simp)).comp
        (f := fun y => (q.b y,w)) (q.smooth.continuous.prodMk continuous_const).continuousAt
  have cf : Continuous F := df.clm_apply (continuous_const.prodMk r.continuous)
  have cr := symbolContinuous A n.1 m.1 (v := fun _ => w) contDiff_const
  rw [← inertiaDerivative (k x)]
  apply sub_eq_zero.mp
  apply ScalarLocalization.localize (μ := volume) (cf.sub cr) _ x
  intro ζ d c
  let v := fun p => (ζ p)^2 • w
  have dv : ContDiff ℝ ∞ v := by unfold v; fun_prop
  have cv : HasCompactSupport v := by
    apply HasCompactSupport.intro (show IsCompact (tsupport ζ) from c)
    intro y h
    simp [v,image_eq_zero_of_notMem_tsupport h]
  have i := shiftIntegrable q.smooth dv r (q.g.compactShift n.2.1 M)
    (fun y => regularQuadratic (k y) (v y))
  have j : Integrable (A.response v N M) := by
    apply (symbolContinuous A n.1 m.1 dv).integrable_of_hasCompactSupport
    apply HasCompactSupport.intro (show IsCompact (tsupport v) from cv)
    intro y h
    simp [Symbol.response,component,image_eq_zero_of_notMem_tsupport h]
  have e := sub_eq_zero.mpr (q.quadraticAction law bg dp a n m dv cv)
  unfold testShift at e
  rw [← integral_sub i j] at e
  refine Eq.trans ?_ e
  apply integral_congr_ae
  filter_upwards with y
  simp only [Pi.sub_apply,F,inertiaDerivative (k y),v,map_smul,
    smul_eq_mul,Symbol.response,component,Pi.smul_apply,mul_sub,Finset.mul_sum,R]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

end SectionData
end Gravity.ClockRecursion
