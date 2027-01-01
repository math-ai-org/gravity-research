module
public import Gravity.ClockRicci

/-! Coordinate momentum divergence. The frame contributes exp(-2a),
and converting the density to a tensor contributes exp(-3a). -/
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

theorem tensor (x : Patch) (i j : I) :
    (p.chart op hw).tensor i j x = p.scale (-5) x * p.Y (coord p.w x) (slot i j) := by
  change (∑ k, ∑ l, (p.scale (-1) x * (if i = k then 1 else 0)) *
    (p.scale (-1) x * (if j = l then 1 else 0)) *
      (p.scale (-3) x * p.Y (coord p.w x) (slot k l))) = _
  simp [mul_ite,ite_mul,← mul_assoc,p.product]
  norm_num

theorem scaleDeriv (a : AnalyticAt ℝ p.a (coord p.w z)) (r : ℝ) (j : I) :
    partialD j (p.scale r) z =
      p.w j * (p.scale r z * (r * deriv p.a (coord p.w z))) := by
  have h := (a.differentiableAt.hasDerivAt.const_mul r).exp
  exact (p.splitD h.differentiableAt j).trans (by rw [h.deriv]; rfl)

theorem tensorD (a : AnalyticAt ℝ p.a (coord p.w z)) (y : AnalyticAt ℝ p.Y (coord p.w z))
    (i j : I) :
    partialD j ((p.chart op hw).tensor i j) z = p.scale (-5) z * p.w j *
      (deriv p.Y (coord p.w z) (slot i j) - 5 * deriv p.a (coord p.w z) *
        p.Y (coord p.w z) (slot i j)) := by
  let f := fun t => p.Y t (slot i j)
  have df : HasDerivAt f (deriv p.Y (coord p.w z) (slot i j)) (coord p.w z) :=
    (hasDerivAt_pi.mp y.differentiableAt.hasDerivAt) (slot i j)
  have d : DifferentiableAt ℝ (f ∘ coord p.w) z := df.differentiableAt.comp z (coord p.w).differentiableAt
  have sd : DifferentiableAt ℝ (p.scale (-5)) z :=
    (a.differentiableAt.const_mul (-5)).exp.comp z (coord p.w).differentiableAt
  have eq : (p.chart op hw).tensor i j = fun x => p.scale (-5) x * (f ∘ coord p.w) x :=
    funext fun x => p.tensor op hw x i j
  have h : fderiv ℝ (f ∘ coord p.w) z (dir j) = p.w j * deriv f (coord p.w z) :=
    p.splitD df.differentiableAt j
  have k := p.scaleDeriv a (-5) j
  unfold partialD at *
  rw [eq, (sd.hasFDerivAt.fun_mul d.hasFDerivAt).fderiv]
  simp [h,k,df.deriv]
  unfold f
  ring

theorem divergence (a : AnalyticAt ℝ p.a (coord p.w z)) (y : AnalyticAt ℝ p.Y (coord p.w z))
    (i : I) : (p.chart op hw).div z i =
      p.scale (-5) z * (contract p.w (deriv p.Y (coord p.w z)) i -
        deriv p.a (coord p.w z) * trP (p.Y (coord p.w z)) * p.w i) := by
  simp only [Chart.div,p.tensorD op hw a y,p.tensor op hw,p.gammaValue op hw]
  fin_cases i <;> norm_num [Fin.sum_univ_three,coeff,contract,slot,trP] <;> ring

theorem reduced (a : AnalyticAt ℝ p.a (coord p.w z)) (φ : AnalyticAt ℝ p.φ (coord p.w z))
    (y : AnalyticAt ℝ p.Y (coord p.w z)) (f : X → ℝ) (b c e U : ℝ) :
    (p.chart op hw).constraints p.field f b c e U z ↔
      constraints f b c e U p.w p.a p.φ p.Y (coord p.w z) := by
  have rhs (i : I) : (p.chart op hw).mom z 6 * (p.chart op hw).raised p.field z i =
      p.scale (-5) z * (p.Y (coord p.w z) 6 * p.w i * deriv p.φ (coord p.w z)) := by
    simp only [Chart.raised,p.upper op hw,p.fieldD φ,ite_mul,zero_mul,Finset.sum_ite_eq,
      Finset.mem_univ,ite_true]
    change p.scale (-3) z * p.Y (coord p.w z) 6 *
      (p.scale (-2) z * (p.w i * deriv p.φ (coord p.w z))) = _
    rw [mul_mul_mul_comm,p.product]
    norm_num
    ring_nf
    simp
  simp only [Chart.constraints,constraints,p.scalar op hw a,p.laplacian op hw φ,
    p.gradient op hw,p.divergence op hw a y,rhs]
  apply and_congr
  · apply iff_of_eq
    congr 1
    unfold potential scale
    change f (physical p.a p.Y (coord p.w z)) - _ - _ - _ + U = _
    ring
  · apply forall_congr'
    intro i
    rw [mul_left_comm, mul_right_inj' (show p.scale (-5) z ≠ 0 from (Real.exp_pos _).ne')]
    constructor <;> intro h <;> linarith

end Data
end Plane
end Gravity.ClockKinetic
