module
public import Gravity.ClockPulledRate

/-! The finite propagator preserves the form because its generator
is obtained by differentiating the same real Hamiltonian twice. -/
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

theorem hessian {z : Modes m} (d : ContDiffAt ℝ 2 H z) (x y : Modes m) :
    ⟪fderiv ℝ (vector H) z x,y⟫.im = fderiv ℝ (fderiv ℝ H) z x y := by
  have e := (sharp m).hasFDerivAt.comp z
    ((d.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  let a := fderiv ℝ (fderiv ℝ H) z x
  let v := (InnerProductSpace.toDual ℝ (Modes m)).symm a
  rw [show fderiv ℝ (vector H) z x = sharp m a from DFunLike.congr_fun e.fderiv x]
  change ⟪-Complex.I • v,y⟫.im = a y
  rw [inner_smul_left]
  have q : ⟪v,y⟫.re = a y := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := Modes m)
  simp [Complex.mul_im,q]

variable (reg : SmoothNear R H) (sol : Trajectory (TorusScheme.chart m) R H Z T)
variable {t : ℝ}

theorem conserved (x y : Modes m) (ht : t ∈ T.closed) :
    ⟪(propagator reg sol).fwd t x,(propagator reg sol).fwd t y⟫.im = ⟪x,y⟫.im := by
  let U := propagator reg sol
  let F := fun r => ⟪U.fwd r x,U.fwd r y⟫.im
  have k (r : ℝ) (hr : r ∈ T.closed) : HasDerivAt F 0 r := by
    have d (v : Modes m) :
        HasDerivAt (fun s => U.fwd s v) (linearization H Z r (U.fwd r v)) r := by
      simpa using! (U.forward r hr).clm_apply (hasDerivAt_const r v)
    have a := Complex.imCLM.hasFDerivAt.comp_hasDerivAt r
      (HasDerivAt.inner ℂ (d x) (d y))
    have c : ContDiffAt ℝ 2 H (Z r) := ((reg _ (sol r hr).1).self_of_nhds).of_le (by simp)
    have b (v w : Modes m) : (⟪v,linearization H Z r w⟫ + ⟪linearization H Z r v,w⟫).im = 0 := by
      rw [Complex.add_im,← inner_conj_symm,Complex.conj_im,linearization,hessian c,hessian c,
        (c.isSymmSndFDerivAt (by norm_num)).eq,neg_add_cancel]
    exact (b (U.fwd r x) (U.fwd r y)) ▸ a
  have e := (convex_Icc T.lo T.hi).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := F) (f' := fun _ => 0) (C := 0)
    (fun r hr => (k r hr).hasDerivWithinAt) (fun _ _ => by simp) T.zero ht
  simpa [F,U.init,sub_eq_zero] using e

theorem pullEval (A : Modes m → ℝ) (x : Modes m) (ht : t ∈ T.closed) :
    ⟪pulled (propagator reg sol) (vector A) t,x⟫.im =
      fderiv ℝ A (Z t) ((propagator reg sol).fwd t x) := by
  rw [pulled,← conserved reg sol _ _ ht,(propagator reg sol).right ht,evaluates]

end Gravity.ClockHamilton
