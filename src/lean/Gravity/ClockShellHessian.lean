module
public import Gravity.ClockShellSigns

/-! Regularity and nondegeneracy of the two kinetic densities. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockKinetic
open Set Filter Topology

theorem polynomial (A Z : ℝ) : AnalyticOnNhd ℝ (kinetic A Z) univ := by
  intro x _
  have a (i : Fin 7) : AnalyticAt ℝ (fun y : X => y i) x :=
    (ContinuousLinearMap.proj i : X →L[ℝ] ℝ).analyticAt _
  have s (i) := (a i).fun_mul (a i)
  have l := ((a 0).fun_add (a 1)).fun_add (a 2)
  exact (analyticAt_const.fun_mul (((((s 0).fun_add (s 1)).fun_add (s 2)).fun_add
    (analyticAt_const.fun_mul (((s 3).fun_add (s 4)).fun_add (s 5)))).fun_sub
      (analyticAt_const.fun_mul (l.fun_mul l)))).fun_add (analyticAt_const.fun_mul (s 6))

def gradientLinear (A Z : ℝ) : X →L[ℝ] (X →L[ℝ] ℝ) :=
  LinearMap.toContinuousLinearMap {
    toFun := fderiv ℝ (kinetic A Z)
    map_add' := by
      intro x y
      ext v
      change fderiv ℝ (kinetic A Z) (x+y) v =
        fderiv ℝ (kinetic A Z) x v + fderiv ℝ (kinetic A Z) y v
      simp only [fun x => (kineticDiff A Z x).2,trP,Pi.add_apply]
      ring
    map_smul' := by
      intro r x
      ext v
      change fderiv ℝ (kinetic A Z) (r • x) v = r * fderiv ℝ (kinetic A Z) x v
      simp only [fun x => (kineticDiff A Z x).2,trP,Pi.smul_apply,smul_eq_mul]
      ring
  }

theorem linearGradient (A Z : ℝ) :
    fderiv ℝ (fderiv ℝ (kinetic A Z)) 0 = gradientLinear A Z :=
  ((gradientLinear A Z).hasFDerivAt (x := 0)).fderiv

theorem nondegenerate {A Z : ℝ} (ha : A ≠ 0) (hz : Z ≠ 0) :
    Function.Injective (fderiv ℝ (fderiv ℝ (kinetic A Z)) 0) := by
  rw [linearGradient]
  intro x y h
  change fderiv ℝ (kinetic A Z) x = fderiv ℝ (kinetic A Z) y at h
  have w (i : Fin 7) (hi : i ≠ 6) :
      2*(x 0*axis i 0 + x 1*axis i 1 + x 2*axis i 2) +
        4*(x 3*axis i 3 + x 4*axis i 4 + x 5*axis i 5) - trP x*trP (axis i) =
      2*(y 0*axis i 0 + y 1*axis i 1 + y 2*axis i 2) +
        4*(y 3*axis i 3 + y 4*axis i 4 + y 5*axis i 5) - trP y*trP (axis i) := by
    apply mul_left_cancel₀ ha
    have z := DFunLike.congr_fun h (axis i)
    rw [(kineticDiff A Z x).2,(kineticDiff A Z y).2,
      show axis i 6 = 0 by simp [axis,Ne.symm hi],mul_zero,mul_zero,
      add_zero,add_zero] at z
    exact z
  have a := w 0 (by decide)
  have b := w 1 (by decide)
  have c := w 2 (by decide)
  have d := w 3 (by decide)
  have e := w 4 (by decide)
  have f := w 5 (by decide)
  have s := DFunLike.congr_fun h (axis 6)
  rw [(kineticDiff A Z x).2,(kineticDiff A Z y).2] at s
  norm_num [axis,Pi.single_apply,trP] at a b c d e f s
  have g := s.resolve_right hz
  funext i
  fin_cases i <;> simp <;> linarith

theorem signExamples {A t : ℝ} (a : Plane.signs A t) :
    let f := kinetic A 1
    AnalyticOnNhd ℝ f univ ∧ (∀ x, f (-x) = f x) ∧
    Function.Injective (fderiv ℝ (fderiv ℝ f) 0) ∧ A/2 ≠ 0 ∧
    (∃ q : Chart, q.solution univ f (-1) (A/2) 0 0 ∧
      V f q.center ≠ 0 ∧ ∃ i, q.slope i ≠ 0) ∧
    weakClosure univ f (-1) (A/2) 0 0 ∧
    ((-1)*A < 0 ∨ ((-1)*A = 1 ∧ A/2 < 0 ∧ A < 0)) := by
  have u : A ≠ 0 := by rcases a with ⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num
  refine ⟨polynomial A 1,?_,nondegenerate u one_ne_zero,div_ne_zero u two_ne_zero,
    Plane.live a,Plane.allSolutions A,(energySigns 0 A t a).2.2.2⟩
  intro x
  simp only [kinetic,trP,Pi.neg_apply]
  ring

end Gravity.ClockKinetic
