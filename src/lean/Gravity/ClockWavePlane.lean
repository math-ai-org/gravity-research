module
public import Gravity.ClockReadingMatched

/-! A transverse perturbation in a principal polarization frame.
The spatial metric has diagonal 1, a², d². Only the propagation
coordinate varies. G and E differentiate half the metric. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockKinetic.Waves
open Filter Topology Set MeasureTheory
open scoped ContDiff

def diag3 (x y z : ℝ) : Matrix3 := ![![x,0,0],![0,y,0],![0,0,z]]

def cometric (a d : ℝ) := diag3 1 (a⁻¹^2) (d⁻¹^2)

def plane (a d l m k n w : ℝ) : Jet.Spatial :=
  ((![(diag3 0 (a*l) (d*m)),0,0],![w,0,0]),
    (![![(diag3 0 (l^2+a*k) (m^2+d*n)),0,0],0,0],0))

def base (a d : ℝ) : X := ![1/2,a^2/2,d^2/2,0,0,0,0]

open ClockRecursion.Potential (metric upper volumeAt)
open scoped Matrix

theorem metricBase (a d : ℝ) :
    metric (base a d) = Matrix.of (diag3 1 (a^2) (d^2)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [metric,ClockRecursion.Potential.tensor,slot,base,diag3] <;> ring

theorem volumeBase {a d : ℝ} (ha : 0 < a) (hd : 0 < d) :
    volumeAt (base a d) = a*d := by
  rw [volumeAt,metricBase,Matrix.det_fin_three]
  simp [diag3,← mul_pow,Real.sqrt_sq (mul_pos ha hd).le]

theorem upperBase {a d : ℝ} (ha : a ≠ 0) (hd : d ≠ 0) :
    upper (base a d) = cometric a d := by
  have e : metric (base a d) * Matrix.of (cometric a d) = 1 := by
    rw [metricBase]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply,Fin.sum_univ_three,diag3,cometric,ha,hd]
  unfold upper
  rw [Matrix.inv_eq_right_inv e]
  rfl

theorem induced {a : ℝ → ℝ} {x l k : ℝ}
    (h : HasDerivAt a l x) (d : HasDerivAt (deriv a) k x)
    (u : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ a y) :
    HasDerivAt (fun t => a t ^ 2 / 2) (a x * l) x ∧
    HasDerivAt (deriv (fun t => a t ^ 2 / 2)) (l^2 + a x*k) x := by
  have r (y) (p : DifferentiableAt ℝ a y) :
      HasDerivAt (fun t => a t ^ 2 / 2) (a y * deriv a y) y := by
    convert (p.hasDerivAt.pow 2).div_const 2 using 1
    ring
  refine ⟨h.deriv ▸ r x h.differentiableAt,?_⟩
  have e := h.fun_mul d
  rw [h.deriv,← sq] at e
  apply e.congr_of_eventuallyEq
  filter_upwards [u] with y hy
  exact (r y hy).deriv

end Gravity.ClockKinetic.Waves
