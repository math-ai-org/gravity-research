module
public import Gravity.ClockDegreeFlux

/-! Localize the spatial response, with compactly supported velocity
fields realizing arbitrary value and first derivative at each point. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
open Jet (Triple)
variable {N M : Patch → ℝ}

theorem prescribe (x : Patch) (v : X) (T : Patch →L[ℝ] X) :
    ∃ w : Patch → X, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ w x = v ∧ HasFDerivAt w T x := by
  obtain ⟨ρ,h,c,e,_⟩ := SpinSymbol.cutoff (K := {x}) isCompact_singleton isOpen_univ (subset_univ _)
  let f := fun y => v + T (y - x)
  have r : ContDiff ℝ ∞ f := by unfold f; fun_prop
  have eq : ρ • f =ᶠ[𝓝 x] f := by
    filter_upwards [e x (mem_singleton _)] with y hy
    simp [Pi.smul_apply',hy]
  have k : HasFDerivAt f T x := by
    simpa only [ContinuousLinearMap.comp_id,Function.comp_def,id_eq] using! ((T.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const x)).const_add v)
  exact ⟨ρ • f,h.smul r,c.smul_right,eq.eq_of_nhds.trans (by simp [f]),k.congr_of_eventuallyEq eq⟩

namespace Geometry
variable (g : Geometry) {L : B × X → ℝ} {b : Patch → B} {O : Set Patch}
  (d : ContDiff ℝ ∞ b) (s : ∀ x v, ContDiffAt ℝ ∞ L (b x,v))

theorem smoothTensor {a : B × X} (r : ContDiffAt ℝ ∞ L a) (i j : I) :
    ContDiffAt ℝ ∞ (fun p : B × X => tensor L p.1 p.2 i j) a :=
  ((r.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).div_const _

def silent (L : B × X → ℝ) (b : Patch → B) (O : Set Patch) :=
  ∀ w : Patch → X, ContDiff ℝ ∞ w → HasCompactSupport w →
    ∀ N M, test O N → test O M → testShift L b w (g.shift N M) = 0

include d s in
theorem localIdentity (h : g.silent L b O) (op : IsOpen O)
    {w : Patch → X} (a : ContDiff ℝ ∞ w) (c : HasCompactSupport w) {x : Patch} (hx : x ∈ O) (i : I) :
    (∑ j, partialD j (flux L b w i j) x) + g.lower L (b x) (w x) x i = 0 := by
  have u (i j : I) : ContDiff ℝ ∞ (flux L b w i j) :=
    contDiff_iff_contDiffAt.mpr fun y =>
      (smoothTensor (s y (w y)) i j).comp (g := fun p : B × X => tensor L p.1 p.2 i j)
        y (d.prodMk a).contDiffAt
  have k : ContDiff ℝ ∞ (fun y => matter L (b y) (w y)) :=
    contDiff_iff_contDiffAt.mpr fun y =>
      (((s y (w y)).fderiv_right (m := ∞) (by simp)).clm_apply
        (contDiffAt_const (c := ((0,axis 6) : B × X)))).comp
          (g := fun p => fderiv ℝ L p (0,axis 6)) y (d.prodMk a).contDiffAt
  have r (i j : I) := (u i j).of_le (show 1 ≤ ∞ by simp)
  have t (i : I) : Continuous (g.drift L b w i) := by
    have y := (contDiff_pi.mp g.regular i)
    exact (continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun l _ =>
      ((contDiff_pi.mp (contDiff_pi.mp y j) l).continuous.mul (u j l).continuous)).sub
        ((contDiff_pi.mp g.smooth i).continuous.mul k.continuous)
  apply divergence_zero r t op _ hx i
  intro N M n m
  rw [← g.weakShift L n m r t]
  exact h w a c N M n m

include d s in
theorem velocityJet (h : g.silent L b O) (op : IsOpen O) {x : Patch} (hx : x ∈ O) (v : X) (T : Patch →L[ℝ] X) (i : I) :
    (∑ j, fderiv ℝ (fun p : B × X => tensor L p.1 p.2 i j)
      (b x,v) (fderiv ℝ b x (dir j),T (dir j))) + g.lower L (b x) v x i = 0 := by
  obtain ⟨w,a,c,e,t⟩ := prescribe x v T
  have u (j : I) : partialD j (flux L b w i j) x =
      fderiv ℝ (fun p : B × X => tensor L p.1 p.2 i j)
        (b x,v) (fderiv ℝ b x (dir j),T (dir j)) := by
    rw [← e]
    have r := ((smoothTensor (s x (w x)) i j).differentiableAt (by simp)).hasFDerivAt
    have q := r.comp x (((d.differentiable (by simp) x).hasFDerivAt).prodMk t)
    exact congrArg (fun f : Patch →L[ℝ] ℝ => f (dir j)) q.fderiv
  simpa only [u,e] using g.localIdentity d s h op a c hx i

end Geometry
end Gravity.ClockRecursion
