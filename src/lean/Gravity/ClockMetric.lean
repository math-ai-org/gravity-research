module
public import Gravity.ClockSpatial

/-! The conformal metric, its volume and Levi-Civita connection. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockKinetic
open MeasureTheory Filter Topology Set
open scoped ContDiff
namespace Plane
namespace Data

variable (p : Data)

def scale (r : ℝ) (z : Patch) := Real.exp (r*p.a (coord p.w z))

def metric (z : Patch) : Matrix I I ℝ := Matrix.diagonal (fun _ => p.scale 2 z)

def field (z : Patch) := p.φ (coord p.w z)

def coeff (k i j : I) := (if k = i then p.w j else 0) + (if k = j then p.w i else 0) -
      (if i = j then p.w k else 0)

theorem product (r s : ℝ) (z : Patch) : p.scale r z * p.scale s z = p.scale (r+s) z := by
  rw [scale,scale,scale,← Real.exp_add,add_mul]

theorem splitD {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {z : Patch} (d : DifferentiableAt ℝ f (coord p.w z)) (i : I) :
    fderiv ℝ (fun x => f (coord p.w x)) z (dir i) = p.w i • deriv f (coord p.w z) := by
  change fderiv ℝ (f ∘ coord p.w) z (dir i) = _
  rw [(d.hasDerivAt.hasFDerivAt.comp z (coord p.w).hasFDerivAt).fderiv]
  simp [coordDir]

variable {W : Set Patch} (op : IsOpen W) (hw : 0 ∈ W)

theorem upper (z : Patch) (i j : I) :
    (p.chart op hw).upper z i j = if i = j then p.scale (-2) z else 0 := by
  have h : p.scale (-1) z * p.scale (-1) z = p.scale (-2) z := by rw [p.product]; norm_num
  change (∑ k, (p.scale (-1) z * (if i = k then 1 else 0)) *
    (p.scale (-1) z * (if j = k then 1 else 0))) = _
  simp [mul_ite,ite_mul,h]

theorem inverse (z : Patch) : p.metric z * (p.chart op hw).upper z = 1 := by
  ext i j
  rw [metric, Matrix.diagonal_mul, p.upper,Matrix.one_apply]
  split
  · rw [p.product]; simp [scale]
  · simp

theorem density (z : Patch) : (p.chart op hw).density z ^ 2 = (p.metric z).det := by
  change p.scale 3 z ^ 2 = _
  rw [metric,Matrix.det_diagonal]
  simp [sq, p.product]
  rw [pow_succ, sq, p.product, p.product]
  norm_num

theorem metricD {z : Patch} (a : DifferentiableAt ℝ p.a (coord p.w z)) (i k j : I) :
    partialD i (fun x => p.metric x k j) z =
      if k = j then p.w i * (p.scale 2 z * (2*deriv p.a (coord p.w z))) else 0 := by
  by_cases e : k = j
  · subst j
    simp only [metric,Matrix.diagonal_apply_eq,ite_true,partialD]
    have h := (a.hasDerivAt.const_mul 2).exp
    exact (p.splitD h.differentiableAt i).trans (by rw [h.deriv]; rfl)
  simp [metric,partialD,e]

theorem connection {z : Patch} (a : DifferentiableAt ℝ p.a (coord p.w z)) (i j k : I) :
    (p.chart op hw).gamma k i j z = (p.chart op hw).connection p.metric k i j z := by
  change deriv p.a (coord p.w z) * p.coeff k i j = _
  simp only [Chart.connection, p.upper, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true,p.metricD a,coeff]
  have t : p.scale (-2) z * p.scale 2 z = 1 := by rw [p.product]; simp [scale]
  conv_rhs => rw [mul_sub,mul_add]
  have h (u : ℝ) : p.scale (-2) z * (u*(p.scale 2 z*(2*deriv p.a (coord p.w z)))) =
      u*(2*deriv p.a (coord p.w z)) := by
    rw [mul_left_comm,← mul_assoc (p.scale (-2) z),t,one_mul]
  simp only [mul_ite,h,mul_zero]
  split_ifs <;> ring

theorem geometric {z : Patch} (a : DifferentiableAt ℝ p.a (coord p.w z))
    (φ : DifferentiableAt ℝ p.φ (coord p.w z)) :
    (p.chart op hw).geometric p.metric p.field z := by
  refine ⟨fun i j => ?_, p.inverse op hw z,Real.exp_pos _,p.density op hw z,
    fun k i j => p.connection op hw a i j k,fun i => ?_⟩
  · simp [metric,Matrix.diagonal_apply,eq_comm]
  · have d (j : I) : partialD j p.field z = p.w j * deriv p.φ (coord p.w z) := p.splitD φ j
    simp [chart,d,mul_ite,ite_mul]
    ring

end Data
end Plane
end Gravity.ClockKinetic
