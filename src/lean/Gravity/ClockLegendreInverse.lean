module
public import Gravity.ClockRecursion
public import Gravity.ClockImplicit

/-! Local velocity coordinates in J.1. The velocity variables are
(K₁₁,K₂₂,K₃₃,K₁₂,K₁₃,K₂₃,V), so their conjugates are twice the diagonal
and four times the off-diagonal entries of π, followed by pφ. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion
open ClockKinetic Filter Topology Set
open scoped ContDiff

def coordinates : (X →L[ℝ] ℝ) →L[ℝ] X :=
  ContinuousLinearMap.pi fun a => ContinuousLinearMap.apply ℝ ℝ (axis a)

theorem coordinatesInjective : Function.Injective coordinates := by
  intro D F h
  have eq (i : Fin 7) : D (axis i) = F (axis i) := congrFun h i
  ext v
  have rep : v = ∑ i, v i • axis i := by
    funext j
    simp [Finset.sum_apply,axis,Pi.single_apply]
  rw [rep,map_sum,map_sum]
  simp only [map_smul,eq]

theorem pairing (D : X →L[ℝ] ℝ) (v : X) :
    D v = ∑ i, coordinates D i * v i := by
  have rep : v = ∑ i, v i • axis i := by
    funext j
    simp [Finset.sum_apply,axis,Pi.single_apply]
  conv_lhs => rw [rep,map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    change D (v i • axis i) = D (axis i) * v i
    rw [map_smul,smul_eq_mul,mul_comm]

variable {H : X → ℝ}

theorem analyticGradient {x : X} (h : AnalyticAt ℝ H x) : AnalyticAt ℝ (momentum H) x :=
  (coordinates.analyticAt _).comp h.fderiv

theorem invertibleGradient (h : AnalyticAt ℝ H 0)
    (nd : Function.Injective (fderiv ℝ (fderiv ℝ H) 0)) :
    ∃ D : X ≃L[ℝ] X, fderiv ℝ (momentum H) 0 = D.toContinuousLinearMap := by
  let D := coordinates.comp (fderiv ℝ (fderiv ℝ H) 0)
  have inj : Function.Injective D := coordinatesInjective.comp nd
  have sur : Function.Surjective D.toLinearMap := LinearMap.injective_iff_surjective.mp inj
  exact ⟨ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr inj)
    (LinearMap.range_eq_top.mpr sur),
    (coordinates.hasFDerivAt.comp 0 h.fderiv.differentiableAt.hasFDerivAt).fderiv⟩

theorem inverseGradient (h : AnalyticAt ℝ H 0)
    (even : ∀ᶠ x in 𝓝 (0:X), H (-x) = H x)
    (nd : Function.Injective (fderiv ℝ (fderiv ℝ H) 0)) :
    ∃ p : X → X, AnalyticAt ℝ p 0 ∧ p 0 = 0 ∧
      (∀ᶠ v in 𝓝 0, momentum H (p v) = v) ∧
      (∀ᶠ y in 𝓝 0, p (momentum H y) = y) := by
  obtain ⟨D,e⟩ := invertibleGradient h nd
  have reg := analyticGradient h
  have ds : HasStrictFDerivAt (momentum H) D.toContinuousLinearMap 0 :=
    e ▸ reg.hasStrictFDerivAt
  let E := ds.toOpenPartialHomeomorph (momentum H)
  have src : (0:X) ∈ E.source := ds.mem_toOpenPartialHomeomorph_source
  have at0 : E 0 = 0 := by
    change coordinates (fderiv ℝ H 0) = 0
    rw [evenOrigin h.differentiableAt even,map_zero]
  have tgt : (0:X) ∈ E.target := at0 ▸ E.map_source src
  have inv : AnalyticAt ℝ E.symm 0 := by
    obtain ⟨p,hp⟩ := reg
    have j : p 1 = (continuousMultilinearCurryFin1 ℝ X X).symm D.toContinuousLinearMap := by
      rw [← e,hp.hasFDerivAt.fderiv]
      exact ((continuousMultilinearCurryFin1 ℝ X X).symm_apply_apply (p 1)).symm
    simpa only [at0] using (E.hasFPowerSeriesAt_symm src hp (i := D) j).analyticAt
  exact ⟨E.symm,inv, by simpa only [at0] using E.left_inv src,
    (E.open_target.eventually_mem tgt).mono fun _ hx => E.right_inv hx,
    (E.open_source.eventually_mem src).mono fun _ hx => E.left_inv hx⟩

end Gravity.ClockRecursion
