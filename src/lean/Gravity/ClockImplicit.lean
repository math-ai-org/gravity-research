module
public import Gravity.ClockChart
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-! Analytic correction in a transverse direction. The correction starts
at second order, leaving both the point and its first derivative unchanged. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockKinetic
open MeasureTheory Filter Topology Set
open scoped ContDiff

theorem solveAnalytic {F : ℝ × ℝ → ℝ} (reg : AnalyticAt ℝ F 0) (zero : F 0 = 0)
    (first : HasDerivAt (fun t => F (t,0)) 0 0) {k : ℝ}
    (second : HasDerivAt (fun t => F (0,t)) k 0) (hk : k ≠ 0) :
    ∃ y : ℝ → ℝ, AnalyticAt ℝ y 0 ∧ y 0 = 0 ∧ HasDerivAt y 0 0 ∧
      ∀ᶠ t in 𝓝 0, F (t,y t) = 0 := by
  let H := fun p : ℝ × ℝ => (p.1, F p)
  have ha : AnalyticAt ℝ H 0 := analyticAt_fst.prod reg
  have hd := reg.differentiableAt.hasFDerivAt
  have a : fderiv ℝ F 0 (1,0) = 0 :=
    (hd.comp_hasDerivAt (f := fun t => (t,(0 : ℝ))) 0 ((hasDerivAt_id' (0:ℝ)).prodMk
      (hasDerivAt_const _ (0:ℝ)))).unique first
  have b : fderiv ℝ F 0 (0,1) = k :=
    (hd.comp_hasDerivAt 0 ((hasDerivAt_const _ (0:ℝ)).prodMk
      (hasDerivAt_id' (0:ℝ)))).unique second
  have derivF (p : ℝ × ℝ) : fderiv ℝ F 0 p = k*p.2 := by
    calc
      _ = fderiv ℝ F 0 (p.1 • ((1,0) : ℝ × ℝ) + p.2 • ((0,1) : ℝ × ℝ)) := by
        simp [Prod.smul_mk, Prod.mk_add_mk]
      _ = _ := by rw [map_add, map_smul, map_smul, a, b]; simp [mul_comm]
  let D := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    (ContinuousLinearEquiv.unitsEquivAut ℝ (.mk0 k hk))
  have eq : fderiv ℝ H 0 = D.toContinuousLinearMap := by
    rw [show fderiv ℝ H 0 = _ from ((hasFDerivAt_fst (𝕜 := ℝ) (p := (0 : ℝ × ℝ))).prodMk hd).fderiv]
    ext <;> simp [D, derivF]
  have ds : HasStrictFDerivAt H D.toContinuousLinearMap 0 := eq ▸ ha.hasStrictFDerivAt
  let E := ds.toOpenPartialHomeomorph H
  have src : (0 : ℝ × ℝ) ∈ E.source := ds.mem_toOpenPartialHomeomorph_source
  have at0 : E 0 = 0 := Prod.ext rfl zero
  have inv : AnalyticAt ℝ E.symm 0 := by
    obtain ⟨p,hp⟩ := ha
    have h : p 1 = (continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) (ℝ × ℝ)).symm
        D.toContinuousLinearMap := by
      rw [← eq, hp.hasFDerivAt.fderiv]
      exact ((continuousMultilinearCurryFin1 ℝ (ℝ × ℝ) (ℝ × ℝ)).symm_apply_apply (p 1)).symm
    simpa only [at0] using (E.hasFPowerSeriesAt_symm src hp (i := D) h).analyticAt
  let y := fun t : ℝ => (E.symm (t,0)).2
  have ay : AnalyticAt ℝ y 0 :=
    analyticAt_snd.comp (inv.comp (f := fun t : ℝ => (t,(0 : ℝ))) (analyticAt_id.prod analyticAt_const))
  have y0 : y 0 = 0 := congrArg Prod.snd (show E.symm 0 = 0 by
    simpa only [at0] using E.left_inv src)
  have sol : ∀ᶠ t in 𝓝 0, F (t,y t) = 0 := by
    have ht : (0 : ℝ × ℝ) ∈ E.target := at0 ▸ E.map_source src
    filter_upwards [(show ContinuousAt (fun t : ℝ => (t,(0:ℝ))) 0 from continuousAt_id.prodMk_nhds continuousAt_const).eventually
      (E.open_target.eventually_mem ht)] with t h
    have id : H (E.symm (t,0)) = (t,0) := E.right_inv h
    have fst : (E.symm (t,0)).1 = t := congrArg Prod.fst id
    change F (t, (E.symm (t,0)).2) = 0
    conv_lhs => arg 1; arg 1; rw [← fst]
    exact congrArg Prod.snd id
  refine ⟨y,ay,y0,?_,sol⟩
  have dy := ay.differentiableAt.hasDerivAt
  have hf : HasFDerivAt F (fderiv ℝ F 0) (0,y 0) := by rw [y0]; exact hd
  have hy := hf.comp_hasDerivAt 0 ((hasDerivAt_id' (0:ℝ)).prodMk dy)
  have z := hy.unique ((hasDerivAt_const _ (0:ℝ)).congr_of_eventuallyEq sol)
  rw [derivF] at z
  rw [show deriv y 0 = 0 from (mul_eq_zero.mp z).resolve_left hk] at dy
  exact dy

end Gravity.ClockKinetic
