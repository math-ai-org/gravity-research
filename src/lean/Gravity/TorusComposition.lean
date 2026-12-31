module
public import Gravity.TorusContinuous
public import Mathlib.Analysis.Calculus.MeanValue

/-! Pointwise composition on continuous fields. Only the range of
the field has to lie in the smooth part of the finite-dimensional
function. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusComposition
open Filter Set TorusParseval
open scoped ContDiff Topology

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def applyAt (A : C(Torus,E →L[ℝ] F)) : C(Torus,E) →L[ℝ] C(Torus,F) :=
  let L : C(Torus,E) →ₗ[ℝ] C(Torus,F) := {
    toFun := fun u => ⟨fun z => A z (u z),by fun_prop⟩
    map_add' := fun u v => ContinuousMap.ext fun z => map_add (A z) (u z) (v z)
    map_smul' := fun c u => ContinuousMap.ext fun z => map_smul (A z) c (u z) }
  L.mkContinuous ‖A‖ fun u => by
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro z
    exact ((A z).le_opNorm (u z)).trans
      (mul_le_mul (A.norm_coe_le_norm z) (u.norm_coe_le_norm z) (norm_nonneg (u z)) (norm_nonneg A))

def applyField : C(Torus,E →L[ℝ] F) →L[ℝ] C(Torus,E) →L[ℝ] C(Torus,F) :=
  let L : C(Torus,E →L[ℝ] F) →ₗ[ℝ] C(Torus,E) →L[ℝ] C(Torus,F) := {
    toFun := applyAt
    map_add' := fun _ _ => ContinuousLinearMap.ext fun _ => ContinuousMap.ext fun _ => rfl
    map_smul' := fun _ _ => ContinuousLinearMap.ext fun _ => ContinuousMap.ext fun _ => rfl }
  have b (A : C(Torus,E →L[ℝ] F)) : ‖L A‖ ≤ 1 * ‖A‖ := by
    rw [one_mul]
    refine ContinuousLinearMap.opNorm_le_bound (applyAt A) (norm_nonneg A) fun u => ?_
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro z
    exact ((A z).le_opNorm (u z)).trans
      (mul_le_mul (A.norm_coe_le_norm z) (u.norm_coe_le_norm z) (norm_nonneg (u z)) (norm_nonneg A))
  ⟨L, AddMonoidHomClass.continuous_of_bound L 1 b⟩

def compose (f : E → F) (x : C(Torus,E)) := ContinuousMap.mkD (fun z => f (x z)) 0

variable {f : E → F} {x : C(Torus,E)}

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem value (h : ∀ z, ContinuousAt f (x z)) (z : Torus) :
    compose f x z = f (x z) :=
  ContinuousMap.mkD_apply_of_continuous
    (continuous_iff_continuousAt.mpr fun a => (h a).comp x.continuous.continuousAt)

theorem near (h : ∀ z, ContDiffAt ℝ 1 f (x z)) :
    ∀ᶠ y in 𝓝 x, ∀ z, ContDiffAt ℝ 1 f (y z) := by
  have c : Continuous (fun p : C(Torus,E) × Torus => p.1 p.2) := by fun_prop
  have a := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := x)
    (P := fun (y : C(Torus,E)) z => ContDiffAt ℝ 1 f (y z)) (fun z _ =>
      (show Tendsto (fun p : C(Torus,E) × Torus => p.1 p.2) (𝓝 (x,z)) (𝓝 (x z))
        from c.continuousAt).eventually ((h z).eventually (by simp)))
  exact a.mono fun _ hy z => hy z (mem_univ _)

theorem estimate {a : E} (h : ContDiffAt ℝ 1 f a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : E × E in 𝓝 (a,a), ‖f p.1 - f p.2 - fderiv ℝ f p.2 (p.1 - p.2)‖ ≤
      ε * ‖p.1 - p.2‖ := by
  have strict := h.hasStrictFDerivAt (h.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero
  have c : ContinuousAt (fun p : E × E => ‖fderiv ℝ f a - fderiv ℝ f p.2‖) (a,a) :=
    (continuousAt_const.sub ((h.continuousAt_fderiv one_ne_zero).comp
      (f := Prod.snd) continuousAt_snd)).norm
  have e := c.eventually (gt_mem_nhds (show ‖fderiv ℝ f a - fderiv ℝ f (a,a).2‖ < ε/2 by
    simpa using half_pos hε))
  filter_upwards [strict.isLittleO.bound (half_pos hε),e] with p hp he
  let u := p.1 - p.2
  have eq : f p.1 - f p.2 - fderiv ℝ f p.2 u = f p.1 - f p.2 - fderiv ℝ f a u +
      (fderiv ℝ f a - fderiv ℝ f p.2) u := by
    change _ = _ + (fderiv ℝ f a u - fderiv ℝ f p.2 u)
    abel
  rw [eq]
  refine (norm_add_le _ _).trans ?_
  have b := ((fderiv ℝ f a - fderiv ℝ f p.2).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right (le_of_lt he) (norm_nonneg _))
  exact (add_le_add hp b).trans_eq (by rw [← add_mul,add_halves])


theorem derivative (h : ∀ z, ContDiffAt ℝ 1 f (x z)) :
    HasFDerivAt (compose f) (applyField (compose (fderiv ℝ f) x)) x := by
  apply HasFDerivAt.of_isLittleO
  apply Asymptotics.isLittleO_iff.mpr
  intro ε hε
  have c : Continuous (fun p : C(Torus,E) × Torus => (p.1 p.2,x p.2)) := by fun_prop
  have all := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := x)
    (P := fun (y : C(Torus,E)) z => ‖f (y z) - f (x z) - fderiv ℝ f (x z) (y z - x z)‖ ≤
      ε * ‖y z - x z‖) (fun z _ => (show Tendsto
        (fun p : C(Torus,E) × Torus => (p.1 p.2,x p.2)) (𝓝 (x,z)) (𝓝 (x z,x z))
        from c.continuousAt).eventually (estimate (h z) hε))
  filter_upwards [near h,all] with y hy e
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro z
  change ‖compose f y z - compose f x z - compose (fderiv ℝ f) x z (y z - x z)‖ ≤ _
  rw [value (fun a => (hy a).continuousAt),value (fun a => (h a).continuousAt),
    value (fun a => (h a).continuousAt_fderiv one_ne_zero)]
  exact (e z (mem_univ _)).trans (mul_le_mul_of_nonneg_left ((y-x).norm_coe_le_norm z) hε.le)


theorem finite (h : ∀ z, ContDiffAt ℝ ∞ f (x z)) (n : ℕ) :
    ContDiffAt ℝ n (compose f) x := by
  induction n generalizing F with
  | zero =>
    refine contDiffAt_zero.mpr ⟨_,(near (fun z => (h z).of_le (by simp))),?_⟩
    exact fun y hy => (derivative hy).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiffAt_succ_iff_hasFDerivAt]
    have dh (z : Torus) : ContDiffAt ℝ ∞ (fderiv ℝ f) (x z) :=
      (h z).fderiv_right (by simp)
    have lin : ContDiff ℝ n (applyField (E := E) (F := F)) :=
      ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := C(Torus,E →L[ℝ] F))
        (F := C(Torus,E) →L[ℝ] C(Torus,F)) applyField
    refine ⟨applyField ∘ compose (fderiv ℝ f),
      ⟨_,near (fun z => (h z).of_le (by simp)),fun _ hy => derivative hy⟩,
      ?_⟩
    exact lin.contDiffAt.comp x (ih dh)

theorem smooth (h : ∀ z, ContDiffAt ℝ ∞ f (x z)) : ContDiffAt ℝ ∞ (compose f) x :=
  contDiffAt_infty.mpr (finite h)

end Gravity.TorusComposition
