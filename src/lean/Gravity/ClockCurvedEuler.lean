module
public import Gravity.ClockCurvedDifferential

/-! The principal coefficient and its derivative are computed from
the density, before taking the formal adjoint. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockKinetic.Jet
open MeasureTheory Filter Topology Set
open scoped ContDiff

/-- A smooth extension of the local coefficient fields. The only
conditions at the origin are the normal frame and volume conditions. -/
structure Background where
  A : Patch → Matrix3
  w : Patch → Spatial
  r : Patch → ℝ
  metric : ContDiff ℝ ∞ A
  fields : ContDiff ℝ ∞ w
  volume : smooth r
  unit : A 0 = unitMetric
  one : r 0 = 1
  parallel : HasFDerivAt A (0 : Patch →L[ℝ] Matrix3) 0
  stationary : HasFDerivAt r (0 : Patch →L[ℝ] ℝ) 0
  normal : (w 0).1.1 = 0

namespace Background
variable (p : Background)
variable (b c e : ℝ) (k : Matrix3) (v : ℝ)

def L (i : I) (x : Patch) :=
  p.r x * dPotential b c e (p.A x) (p.w x) (linearJet k v i)
def Q (i j : I) (x : Patch) :=
  p.r x * leading b e (p.A x) (secondJet k v (hessianJet i j))

theorem regularL (i : I) : smooth (p.L b c e k v i) :=
  p.volume.mul ((((smoothPotential b c e).fderiv_right (m := ∞) (by simp)).comp
    (p.metric.prodMk p.fields)).clm_apply contDiff_const)

theorem regularQ (i j : I) : smooth (p.Q b e k v i j) :=
  p.volume.mul ((smoothLeading b e _).comp p.metric)

theorem flatQ (i j l : I) : partialD l (p.Q b e k v i j) 0 = 0 := by
  have d := (smoothLeading b e (secondJet k v (hessianJet i j))).differentiable (by simp) (p.A 0)
  have z := p.stationary.fun_mul (d.hasFDerivAt.comp 0 p.parallel)
  unfold partialD Q
  simp only [Function.comp_def] at z
  rw [z.fderiv]
  simp

theorem differentialAt (x : Patch) (n : I → ℝ) (H : Matrix3) :
    evaluate (p.L b c e k v) (p.Q b e k v) x n H =
      p.r x * dPotential b c e (p.A x) (p.w x) (0,firstJet k v n,secondJet k v H) := by
  simp only [L,Q,evaluate,components,Finset.mul_sum,mul_add,mul_assoc]

theorem principalAt (n : I → ℝ) (H : Matrix3) :
    evaluate (p.L b c e k v) (p.Q b e k v) 0 n H =
      deriv (density b c e k v (p.w 0).1.2 n H) 0 := by
  rw [p.differentialAt,p.one,one_mul,p.unit,← inFrame b c e k v _ _ _ (p.w 0).2,
    ← p.normal]

theorem eulerAt (f : X → ℝ) (x : X) {N : Patch → ℝ} (n : smooth N) :
    let l := p.L b c e (velocity f x) (V f x)
    let q := p.Q b e (velocity f x) (V f x)
    adjoint l q N 0 - N 0 * adjoint l q 1 0 =
      force f b c e x (p.w 0).1.2 (fun i => partialD i N 0) (fun j i => partialD j (partialD i N) 0) :=
  (euler (p.regularL b c e _ _) (p.regularQ b e _ _) 0 (p.flatQ b e _ _) f b c e x _
    (p.principalAt b c e _ _) n).2

end Background
end Gravity.ClockKinetic.Jet
