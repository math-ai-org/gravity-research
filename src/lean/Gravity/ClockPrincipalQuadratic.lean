module
public import Gravity.ClockPrincipalSymbol

/-! Identify the degree-zero density and extract the actual degree-two
coefficient, including the factor 1/2 from the Taylor expansion. -/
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

def quadratic (H : B → X → ℝ) (p : B × X) := slice (scaled H) 2 p / 2

theorem regularQuadratic (h : Regular H z) (w : X) :
    ContDiffAt ℝ ∞ (quadratic H) (z,w) :=
  (sliceSmooth (smoothScaled h w) 2).div_const 2

theorem quadraticRate (h : Regular H z) (w : X) (u : B × X) :
    2 * fderiv ℝ (quadratic H) (z,w) u = fderiv ℝ (slice (scaled H) 2) (z,w) u := by
  have d := (sliceSmooth (smoothScaled h w) 2).differentiableAt (by simp)
  have a := d.hasFDerivAt.mul_const (2:ℝ)⁻¹
  unfold quadratic
  simp only [div_eq_mul_inv]
  rw [a.fderiv]
  simp

theorem quadraticParity (h : Regular H z) (w : X) :
    quadratic H (z,-w) = quadratic H (z,w) := by
  have e (y : X) : slice (scaled H) 2 (z,y) = radial 2 (lagrangian (H z)) y :=
    stageEq (smoothScaled h y) 2
  rw [quadratic,quadratic,e,e,evenRadial (evenLegendre h.analytic h.even h.hessian)]

theorem quadraticRest (h : Regular H z) : quadratic H (z,0) = 0 := by
  have e : slice (scaled H) 2 (z,0) = radial 2 (lagrangian (H z)) 0 :=
    stageEq (smoothScaled h 0) 2
  rw [quadratic,e,radialOrigin _ 1,zero_div]

omit [FiniteDimensional ℝ B] in
theorem restRate (h : ∀ᶠ y in 𝓝 z, Regular H y ∧ H y 0 = -P y)
    (d : DifferentiableAt ℝ P z) (w : X) (u : B) :
    fderiv ℝ (slice (scaled H) 0) (z,w) (u,0) = fderiv ℝ P z u := by
  have eq : slice (scaled H) 0 =ᶠ[𝓝 (z,w)] P ∘ Prod.fst := by
    filter_upwards [(continuous_fst.tendsto (z,w)).eventually h] with y hy
    obtain ⟨a,e⟩ := hy
    change lagrangian (H y.1) ((0:ℝ) • y.2) = P y.1
    rw [zero_smul,(legendre a.analytic a.even a.hessian).2.1,e,neg_neg]
  rw [eq.fderiv_eq,(d.hasFDerivAt.comp (z,w) hasFDerivAt_fst).fderiv]
  rfl

omit [FiniteDimensional ℝ B] in
theorem shiftIntegrable {L : B × X → ℝ} {R : Patch → X} (d : ContDiff ℝ ∞ b)
    (a : ContDiff ℝ ∞ v) (r : ContDiff ℝ ∞ R) (c : HasCompactSupport R)
    (s : ∀ x, ContDiffAt ℝ ∞ L (b x,v x)) :
    Integrable (fun x => fderiv ℝ L (b x,v x) (0,R x)) := by
  have f : Continuous (fun x => fderiv ℝ L (b x,v x)) :=
    continuous_iff_continuousAt.mpr fun x =>
      ((s x).continuousAt_fderiv (by simp)).comp
        (f := fun y => (b y,v y)) (d.continuous.prodMk a.continuous).continuousAt
  apply (f.clm_apply (continuous_const.prodMk r.continuous)).integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (show IsCompact (tsupport R) from c)
  intro x hx
  rw [image_eq_zero_of_notMem_tsupport hx,show ((0,0) : B × X) = 0 from rfl,map_zero]

end Gravity.ClockRecursion
