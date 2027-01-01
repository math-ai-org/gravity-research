module
public import Gravity.ClockLegendreSmooth

/-! Differentiating the Legendre transform with a moving background.
The derivatives of the inverse cancel by stationarity. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion
open ClockKinetic Filter Topology Set
open scoped ContDiff
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  {H : B → X → ℝ} {z : B}

def lag (H : B → X → ℝ) (x : B × X) := lagrangian (H x.1) x.2

omit [FiniteDimensional ℝ B] in
theorem velocityDerivative {x : B × X}
    (h : DifferentiableAt ℝ (Function.uncurry H) x) (w : X) :
    fderiv ℝ (Function.uncurry H) x (0,w) = ∑ i, momentum (H x.1) x.2 i * w i := by
  have t := h.hasFDerivAt.comp (f := fun y : X => (x.1,y)) x.2
    ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id (𝕜 := ℝ) x.2))
  have eq : fderiv ℝ (H x.1) x.2 w =
      fderiv ℝ (Function.uncurry H) x (0,w) := congrArg (fun f : X →L[ℝ] ℝ => f w) t.fderiv
  exact eq.symm.trans (pairing _ _)

omit [FiniteDimensional ℝ B] in
theorem chain {x : B × X} (i : DifferentiableAt ℝ (recoverMap H) x)
    (s : DifferentiableAt ℝ (lag H) x)
    (h : DifferentiableAt ℝ (Function.uncurry H) (recoverMap H x))
    (right : momentum (H x.1) (inverse (H x.1) x.2) = x.2) (v : B × X) :
    fderiv ℝ (lag H) x v =
      (∑ j, inverse (H x.1) x.2 j * v.2 j) -
        fderiv ℝ (Function.uncurry H) (recoverMap H x) (v.1,0) := by
  let w := (fderiv ℝ (recoverMap H) x v).2
  let P := inverse (H x.1) x.2
  let l := fun t : ℝ => x + t • v
  have d : HasDerivAt l v 0 := by
    simpa [l] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have at0 : l 0 = x := by simp [l]
  have u := i.hasFDerivAt.comp_hasDerivAt_of_eq 0 d at0.symm
  have b : (fderiv ℝ (recoverMap H) x v).1 = v.1 :=
    congrArg (fun f : (B × X) →L[ℝ] B => f v) (i.hasFDerivAt.fst.unique hasFDerivAt_fst)
  have m : HasDerivAt (fun t => ∑ j, (recoverMap H (l t)).2 j * (l t).2 j)
      (∑ j, (w j * x.2 j + P j * v.2 j)) 0 := by
    apply HasDerivAt.fun_sum
    intro j _
    have t := (hasDerivAt_pi.mp u.snd j).fun_mul (hasDerivAt_pi.mp d.snd j)
    simpa only [Function.comp_apply,at0] using! t
  have k := h.hasFDerivAt.comp_hasDerivAt_of_eq 0 u (by simp [at0])
  have e := (s.hasFDerivAt.comp_hasDerivAt_of_eq 0 d at0.symm).unique (m.fun_sub k)
  have split : fderiv ℝ (recoverMap H) x v = (v.1,0) + (0,w) :=
    Prod.ext (by simp [b]) (by simp [w])
  rw [e,split,map_add,velocityDerivative h w]
  change (∑ j, (w j * x.2 j + P j * v.2 j)) -
    (_ + ∑ j, momentum (H x.1) (inverse (H x.1) x.2) j * w j) = _
  rw [right,Finset.sum_add_distrib]
  simp only [P,mul_comm]
  ring

theorem legendreDifferential (a : Regular H z) :
    ∀ᶠ x in 𝓝 (z,(0:X)), ∀ v : B × X, fderiv ℝ (lag H) x v =
      (∑ j, inverse (H x.1) x.2 j * v.2 j) -
        fderiv ℝ (Function.uncurry H) (recoverMap H x) (v.1,0) := by
  obtain ⟨i,r⟩ := parameterInverse a
  have e : recoverMap H (z,0) = (z,0) :=
    Prod.ext rfl (localBranch a.analytic a.even a.hessian).2.1
  have t : Tendsto (recoverMap H) (𝓝 (z,0)) (𝓝 (z,0)) := by simpa only [e] using i.continuousAt.tendsto
  have j : (1 : WithTop ℕ∞) ≤ ∞ := by simp
  filter_upwards [r,(i.of_le j).eventually (by simp),((smoothLagrangian a).of_le j).eventually
    (by simp),t.eventually ((a.smooth.of_le j).eventually (by simp))] with x q u v w
  exact chain (u.differentiableAt one_ne_zero) (v.differentiableAt one_ne_zero)
    (w.differentiableAt one_ne_zero) q

end Gravity.ClockRecursion
