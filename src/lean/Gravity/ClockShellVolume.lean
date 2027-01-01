module
public import Gravity.ClockPotentialMetric
public import Gravity.ClockCurvedExtension

/-! Density derivative on an actual analytic solution, in the moving
coordinates of the chart rather than only at the normal origin. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockKinetic.Chart
open MeasureTheory Set Filter Topology
open scoped ContDiff Matrix Matrix.Norms.Operator
variable {q : Chart} {g : Metric} {φ : Patch → ℝ} {x : Patch} {f : X → ℝ}
  {Ω : Set X} {b c e U A Z : ℝ} {N M : Patch → ℝ}

theorem contracted (a : q.geometric g φ x) (i : I) :
    ∑ k, q.gamma k k i x =
      (∑ k, ∑ l, q.upper x k l * partialD i (fun y => g y l k) x) / 2 := by
  have s (j k) : q.upper x j k = q.upper x k j := by simp [upper,mul_comm]
  have p : (∑ k, ∑ l, q.upper x k l * partialD k (fun y => g y l i) x) =
      ∑ k, ∑ l, q.upper x k l * partialD l (fun y => g y k i) x := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun j _ => by rw [s j]
  simp only [a.2.2.2.2.1,connection,mul_sub,mul_add,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,← Finset.sum_div,p]
  ring

theorem densityDerivative (hx : x ∈ q.patch) (d : q.analytic g φ x)
    (a : ∀ y ∈ q.patch, q.geometric g φ y) (i : I) :
    partialD i q.density x = q.density x * ∑ k, q.gamma k k i x := by
  have v : DifferentiableAt ℝ g x :=
    (GraphCoordinates.matrix (F := g) (n := ∞) fun j k =>
      (d.2.2.2.1 j k).contDiffAt).differentiableAt (by simp)
  have p := a x hx
  have pos := p.2.2.1
  have u := isUnit_iff_ne_zero.mpr (show (g x).det ≠ 0 by
    rw [← p.2.2.2.1]; positivity)
  have inv : (g x)⁻¹ = q.upper x :=
    Matrix.inv_eq_right_inv p.2.1
  have w : q.density * q.density =ᶠ[𝓝 x] (fun M : Matrix I I ℝ => M.det) ∘ g := by
    filter_upwards [q.op.mem_nhds hx] with y hy
    exact (sq (q.density y)).symm.trans (a y hy).2.2.2.1
  have d' := d.2.2.1.differentiableAt
  have h := DFunLike.congr_fun (w.fderiv_eq (𝕜 := ℝ)) (dir i)
  rw [fderiv_mul d' d',fderiv_comp x (ClockLocal.det.differentiable (by simp) (g x)) v,
    ContinuousLinearMap.comp_apply] at h
  replace h := h.trans (ClockRecursion.Potential.jacobi u _)
  rw [inv] at h
  have k (j l) : fderiv ℝ g x (dir i) j l = partialD i (fun y => g y j l) x :=
    (DFunLike.congr_fun ((GraphLog.entry j l).hasFDerivAt.comp x v.hasFDerivAt).fderiv
      (dir i)).symm
  change q.density x * partialD i q.density x + q.density x * partialD i q.density x =
    (g x).det * (q.upper x * fderiv ℝ g x (dir i)).trace at h
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,← p.2.2.2.1] at h
  rw [contracted p]
  simp only [← k]
  apply mul_left_cancel₀ pos.ne'
  linear_combination h/2

end Gravity.ClockKinetic.Chart
