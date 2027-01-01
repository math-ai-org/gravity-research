module
public import Gravity.ClockShellVolume

/-! On the momentum constraint, the smeared spatial generator is
the integral of a divergence. The boundary term has compact support. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockKinetic.Chart
open MeasureTheory Set Filter Topology
open scoped ContDiff Matrix Matrix.Norms.Operator
variable {q : Chart} {g : Metric} {φ : Patch → ℝ} {x : Patch} {f : X → ℝ}
  {Ω : Set X} {b c e U A Z : ℝ} {N M : Patch → ℝ}

def current (q : Chart) (N M : Patch → ℝ) (i j : I) :=
  q.density * q.tensor i j * Y N M i

theorem tensorSmooth (a : q.analytic g φ x) (i j : I) : ContDiffAt ℝ 1 (q.tensor i j) x := by
  obtain ⟨_,p,_,_,r,_⟩ := a
  apply ContDiffAt.sum
  intro l _
  apply ContDiffAt.sum
  intro k _
  exact ((r i l).contDiffAt.mul (r j k).contDiffAt).mul (contDiffAt_pi.mp p.contDiffAt _)

theorem currentSmooth (a : ∀ x ∈ q.patch, q.analytic g φ x)
    (n : test q.patch N) (m : test q.patch M) (i j : I) :
    ContDiff ℝ 1 (q.current N M i j) ∧ HasCompactSupport (q.current N M i j) := by
  obtain ⟨h,k⟩ := regularY n m i
  refine ⟨contDiff_iff_contDiffAt.mpr fun x => ?_,k.mul_left⟩
  by_cases hx : x ∈ q.patch
  · exact ((a x hx).2.2.1.contDiffAt.mul (tensorSmooth (a x hx) i j)).mul h.contDiffAt
  apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
  filter_upwards [n.2.2 x hx,m.2.2 x hx] with t ht mt
  simp [current,Y,lapsePair,ht,mt]

theorem currentRate (a : q.analytic g φ x) (n : test q.patch N) (m : test q.patch M)
    (i j : I) :
    partialD j (q.current N M i j) x =
      q.density x * q.tensor i j x * partialD j (Y N M i) x +
      q.density x * partialD j (q.tensor i j) x * Y N M i x +
      partialD j q.density x * q.tensor i j x * Y N M i x := by
  have p := a.2.2.1.differentiableAt
  have t := (tensorSmooth a i j).differentiableAt one_ne_zero
  have w := (regularY n m i).1.differentiable one_ne_zero x
  rw [current,partialD,fderiv_mul (p.mul t) w,fderiv_mul p t]
  change q.density x * q.tensor i j x * partialD j (Y N M i) x +
    Y N M i x * (q.density x * partialD j (q.tensor i j) x +
    q.tensor i j x * partialD j q.density x) = _
  ring

theorem boundaryZero {h : Patch → ℝ} (d : ContDiff ℝ 1 h) (k : HasCompactSupport h)
    (i : I) :
    Integrable (partialD i h) ∧ (∫ x, partialD i h x) = 0 := by
  have p : Integrable (partialD i h) := (continuousD d i).integrable_of_hasCompactSupport (k.fderiv_apply ℝ (dir i))
  have l := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (MeasureTheory.volume : Measure Patch)) (v := dir i) (f := fun _ : Patch => (1:ℝ)) (g := h)
    (by simp) (by simp only [one_mul]; exact p) (by simpa using d.continuous.integrable_of_hasCompactSupport k)
    (fun _ _ => differentiableAt_const _) (fun x _ => d.differentiable one_ne_zero x)
  exact ⟨p,by simpa [partialD] using l⟩

end Gravity.ClockKinetic.Chart
