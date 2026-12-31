module
public import Gravity.TorusDensityHessian
public import Gravity.TorusComposition
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Finite-dimensional smoothness of the harmonic density on a
frame chart. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusSmoothDensity
open TorusFrame TorusCoordinates TorusLocal TorusGraph TorusPointHessian
open HarmonicDensity
open scoped ContDiff Matrix

structure SmoothAt (e : Components → Tetrad) (v : Components) : Prop where
  basis : ∀ i j, ContDiffAt ℝ ∞ (fun y => (e y).E i j) v
  inverse : ∀ i j, ContDiffAt ℝ ∞ (fun y => (e y).R i j) v

variable {e : Components → Tetrad} {x : Point} {v : Components}

theorem volume (h : SmoothAt e v) : ContDiffAt ℝ ∞ (fun a => |(e a).R.det|) v := by
  have d : ContDiffAt ℝ ∞ (fun a => (e a).R.det) v := by
    simp only [Matrix.det_apply']
    have entries := h.inverse
    fun_prop
  have nz := abs_pos.mp (TorusCoordinates.volume (e v))
  simpa only [Real.sqrt_sq_eq_abs] using (d.pow 2).sqrt (pow_ne_zero _ nz)

theorem component (h : SmoothAt e (x (some none))) (i j : Fin 4) :
    ContDiffAt ℝ ∞ (fun p : Point => (e (p (some none))).E i j) x :=
  (h.basis i j).comp (f := fun p : Point => p (some none)) x (by fun_prop)

theorem metricPart (h : SmoothAt e (x (some none))) (a : Slot) (i j : Fin 4) :
    ContDiffAt ℝ ∞ (fun p : Point => ((frame (e (p (some none)))).forward (p a)).1 i j) x := by
  change ContDiffAt ℝ ∞ (fun p : Point => ((e (p (some none))).E *
    Matrix.of (raw (p a)).1 * (e (p (some none))).Eᵀ) i j) x
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.of_apply,raw,
    LinearMap.coe_mk,AddHom.coe_mk]
  have entries := component h
  fun_prop

theorem directionSmooth (h : SmoothAt e (x (some none))) (i : Column) :
    ContDiffAt ℝ ∞ (fun p : Point => direction (cov (e (p (some none))) i)
      ((frame (e (p (some none)))).forward (p (index i)))) x := by
  have c := component h
  have g := metricPart h
  change ContDiffAt ℝ ∞ (fun p : Point => ((fun a b d => (e (p (some none))).E a (number i) *
    ((frame (e (p (some none)))).forward (p (index i))).1 b d),
    fun a => (e (p (some none))).E a (number i) * p (index i) 10)) x
  apply ContDiffAt.prodMk
  · exact contDiffAt_pi.mpr fun a => contDiffAt_pi.mpr fun b => contDiffAt_pi.mpr fun d =>
      (c a (number i)).mul (g (index i) b d)
  · exact contDiffAt_pi.mpr fun a => (c a (number i)).mul
      (show ContDiffAt ℝ ∞ (fun p : Point => p (index i) 10) x by fun_prop)

theorem differentialSmooth (h : SmoothAt e (x (some none))) :
    ContDiffAt ℝ ∞ (fun p : Point => differential (e (p (some none))) p) x := by
  simp only [TorusPointHessian.value]
  exact (ContDiffAt.sum (fun i _ => directionSmooth h (some i))).add (directionSmooth h none)

def continuousForm (B : ℝ) : Data →L[ℝ] Data →L[ℝ] ℝ :=
  let L : Data →ₗ[ℝ] Data →L[ℝ] ℝ := {
    toFun := fun z => (form B 1 z).toContinuousLinearMap
    map_add' := fun a b => ContinuousLinearMap.ext fun x => by
      change form B 1 (a + b) x = _
      rw [map_add]
      rfl
    map_smul' := fun a b => ContinuousLinearMap.ext fun x => by
      change form B 1 (a • b) x = _
      rw [map_smul]
      rfl }
  L.toContinuousLinearMap

theorem density (B : ℝ) (h : SmoothAt e (x (some none))) :
    ContDiffAt ℝ ∞ (integrand B e) x := by
  let m := fun p : Point => differential (e (p (some none))) p
  have eq : integrand B e = fun p => |(e (p (some none))).R.det| * continuousForm B (m p) (m p) := by
    funext p
    let r := e (p (some none))
    change TorusLocal.density B r p = |r.R.det| * form B 1 (differential r p) (differential r p)
    rw [TorusPointHessian.value]
    simp only [form,one_smul]
    rfl
  rw [eq]
  have dm := differentialSmooth h
  exact ((volume h).comp (f := fun p : Point => p (some none)) x (by fun_prop)).mul
    (((continuousForm B).contDiff.contDiffAt.comp x dm).clm_apply dm)


theorem hessian (B : ℝ) (h : SmoothAt e (x (some none))) :
    ContDiffAt ℝ ∞ (TorusDensityHessian.Hessian B e) x :=
  ((density B h).fderiv_right (m := ∞) (by simp)).fderiv_right (by simp)

theorem timeSquare (h : SmoothAt e (x (some none))) :
    ContDiffAt ℝ ∞ (fun p : Point => HarmonicSymbol.squared (time (e (p (some none))))) x := by
  have c := component h
  unfold time HarmonicSymbol.squared
  fun_prop

theorem gram (h : SmoothAt e (x (some none))) (i j : Column) :
    ContDiffAt ℝ ∞ (fun p : Point => HarmonicCone.gram (cov (e (p (some none))) i)
      (cov (e (p (some none))) j)) x := by
  have c := component h
  unfold cov HarmonicCone.gram
  fun_prop

theorem lapse (h : SmoothAt e (x (some none))) (t : HarmonicSymbol.squared (time (e (x (some none)))) < 0) :
    ContDiffAt ℝ ∞ (fun p : Point => HarmonicCone.lapse (time (e (p (some none))))) x :=
  (contDiffAt_const.div (timeSquare h) t.ne).sqrt
    (div_ne_zero (by norm_num) t.ne)

theorem shift (h : SmoothAt e (x (some none))) (t : HarmonicSymbol.squared (time (e (x (some none)))) < 0)
    (i : TorusWave.Axis) : ContDiffAt ℝ ∞ (fun p : Point => HarmonicCone.shift
      (time (e (p (some none)))) (cov (e (p (some none))) (some i))) x :=
  (gram h none (some i)).neg.div (timeSquare h) t.ne

theorem spatial (h : SmoothAt e (x (some none))) (t : HarmonicSymbol.squared (time (e (x (some none)))) < 0)
    (i j : TorusWave.Axis) : ContDiffAt ℝ ∞ (fun p : Point => HarmonicCone.inverse
      (time (e (p (some none)))) (cov (e (p (some none))) (some i))
      (cov (e (p (some none))) (some j))) x :=
  (gram h (some i) (some j)).sub (((gram h none (some i)).mul (gram h none (some j))).div
    (timeSquare h) t.ne)

end Gravity.TorusSmoothDensity
