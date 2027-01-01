module
public import Gravity.ClockMetric

/-! Scalar curvature, scalar Laplacian and gradient of the plane data.
The calculation includes the quadratic connection terms. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockKinetic
open MeasureTheory Filter Topology Set
open scoped ContDiff
namespace Plane
namespace Data

variable (p : Data)

variable {W : Set Patch} (op : IsOpen W) (hw : 0 ∈ W)
  {z : Patch}

theorem gammaD (a : AnalyticAt ℝ p.a (coord p.w z)) (m k i j : I) :
    partialD m ((p.chart op hw).gamma k i j) z =
      p.w m * deriv (deriv p.a) (coord p.w z) * p.coeff k i j := by
  let f := fun x => deriv p.a (coord p.w x)
  have d : DifferentiableAt ℝ f z := a.deriv.differentiableAt.comp z (coord p.w).differentiableAt
  have h : fderiv ℝ f z (dir m) = p.w m * deriv (deriv p.a) (coord p.w z) :=
    p.splitD a.deriv.differentiableAt m
  change fderiv ℝ (fun x => f x * p.coeff k i j) z (dir m) = _
  rw [(d.hasFDerivAt.mul_const _).fderiv]
  simp [h,mul_comm]

theorem gammaValue (x : Patch) (k i j : I) :
    (p.chart op hw).gamma k i j x = deriv p.a (coord p.w x) * p.coeff k i j := rfl

theorem traceRicci (a : AnalyticAt ℝ p.a (coord p.w z)) :
    ∑ i, (p.chart op hw).ricci z i i =
      -norm2 p.w * (4*deriv (deriv p.a) (coord p.w z) + 2*(deriv p.a (coord p.w z))^2) := by
  simp only [Chart.ricci,p.gammaD op hw a,p.gammaValue op hw]
  norm_num [Fin.sum_univ_three,coeff,norm2]
  ring

theorem scalar (a : AnalyticAt ℝ p.a (coord p.w z)) :
    (p.chart op hw).scalar z =
      p.scale (-2) z * (-norm2 p.w * (4*deriv (deriv p.a) (coord p.w z) +
        2*(deriv p.a (coord p.w z))^2)) := by
  simp only [Chart.scalar,p.upper op hw,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,
    ite_true,← Finset.mul_sum,p.traceRicci op hw a]

theorem fieldD (φ : AnalyticAt ℝ p.φ (coord p.w z)) (i : I) :
    partialD i p.field z = p.w i * deriv p.φ (coord p.w z) := p.splitD φ.differentiableAt i

theorem fieldDD (φ : AnalyticAt ℝ p.φ (coord p.w z)) (i j : I) :
    partialD j (partialD i p.field) z = p.w i * (p.w j * deriv (deriv p.φ) (coord p.w z)) := by
  let f := fun x => deriv p.φ (coord p.w x)
  have d : DifferentiableAt ℝ f z := φ.deriv.differentiableAt.comp z (coord p.w).differentiableAt
  have h : fderiv ℝ f z (dir j) = p.w j * deriv (deriv p.φ) (coord p.w z) :=
    p.splitD φ.deriv.differentiableAt j
  have eq : partialD i p.field =ᶠ[𝓝 z] fun x => p.w i * f x := by
    filter_upwards [(coord p.w).continuous.continuousAt.eventually φ.eventually_analyticAt] with y hy
    exact p.fieldD hy i
  change fderiv ℝ (partialD i p.field) z (dir j) = _
  rw [eq.fderiv_eq (𝕜 := ℝ), (d.hasFDerivAt.const_mul _).fderiv]
  simp [h]

theorem laplacian (φ : AnalyticAt ℝ p.φ (coord p.w z)) :
    (p.chart op hw).laplacian p.field z =
      p.scale (-2) z * norm2 p.w * (deriv (deriv p.φ) (coord p.w z) +
        deriv p.a (coord p.w z) * deriv p.φ (coord p.w z)) := by
  simp only [Chart.laplacian,p.upper op hw,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,
    ite_true,p.fieldDD φ,p.fieldD φ,p.gammaValue op hw]
  norm_num [coeff,norm2,Fin.sum_univ_three]
  ring

theorem gradient (x : Patch) :
    ∑ i, (p.chart op hw).grad x i ^ 2 =
      p.scale (-2) x * norm2 p.w * (deriv p.φ (coord p.w x))^2 := by
  change ∑ i, (p.scale (-1) x * deriv p.φ (coord p.w x) * p.w i)^2 = _
  have h : p.scale (-1) x ^ 2 = p.scale (-2) x := by rw [sq,p.product]; norm_num
  simp only [mul_pow,h,norm2,← Finset.mul_sum]
  ring

end Data
end Plane
end Gravity.ClockKinetic
