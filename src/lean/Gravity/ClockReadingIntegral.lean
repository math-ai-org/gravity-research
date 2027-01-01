module
public import Gravity.ClockReadingConnected

/-! Separate the normal bracket from the shift term in the measured
defect. Both integrals exist on the support of the lapses. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff
open Jet (smooth adjoint partialGrad partialHess evaluate Triple Second)

namespace Reading
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {H : B → X → ℝ} {J : Prolongation B} {O : Set Patch}
  {N M : Patch → ℝ} {P Q R : Patch → X} {x : Patch}

def shiftValue (P R : Patch → X) := ∫ x, ∑ i, P x i * R x i

def normal (J : Prolongation B) (H : B → X → ℝ) (b : Patch → B)
    (P : Patch → X) (N M : Patch → ℝ) :=
  ∫ x, fderiv ℝ (Function.uncurry H) (b x,P x)
    (-(J.exchange N M (Prolongation.velocities H b P) x),0)

theorem shiftFinite (p : ContDiff ℝ ∞ P) (r : ContDiff ℝ ∞ R) (k : HasCompactSupport R) :
    Integrable (fun x => ∑ i, P x i * R x i) := by
  have e : Continuous (fun x => ∑ i, P x i * R x i) :=
    continuous_finsetSum _ fun i _ => (contDiff_pi.mp p i).continuous.mul
      (contDiff_pi.mp r i).continuous
  apply e.integrable_of_hasCompactSupport
  exact HasCompactSupport.intro (show IsCompact (tsupport R) from k) fun x h =>
    by simp [image_eq_zero_of_notMem_tsupport h]

variable {b : Patch → B} {V : Set Patch}
  (a : ContDiff ℝ ∞ b) (p : ContDiff ℝ ∞ P)
  (s : ∀ y ∈ V, ContDiffAt ℝ ∞ (Function.uncurry H) (b y,P y))
  (n : test V N) (m : test V M)
include a p s n

theorem cutoff : ContDiff ℝ ∞ (N • Prolongation.velocities H b P) := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  by_cases h : y ∈ V
  · exact n.1.contDiffAt.smul ((velocityRegular (s y h)).snd.comp
      (f := fun u => (b u,P u)) y (a.prodMk p).contDiffAt)
  apply (contDiffAt_const (c := (0:X))).congr_of_eventuallyEq
  filter_upwards [n.2.2 y h] with x k
  simp [Pi.smul_apply',k]

include m in
theorem normalFinite :
    Integrable (fun x => fderiv ℝ (Function.uncurry H) (b x,P x)
      (-(J.exchange N M (Prolongation.velocities H b P) x),0)) := by
  let D := J.exchange N M (Prolongation.velocities H b P)
  let F := fun x => fderiv ℝ (Function.uncurry H) (b x,P x) (-(D x),0)
  have d : Continuous D :=
    (m.1.continuous.smul (J.regular _ (cutoff a p s n)).continuous).sub
      (n.1.continuous.smul (J.regular _ (cutoff a p s m)).continuous)
  have nil (x) (h : N x = 0) (j : M x = 0) : F x = 0 := by
    have z : D x = 0 := by simp [D,Prolongation.exchange,Pi.smul_apply',h,j]
    simp [F,z,show ((0,0) : B × X) = 0 from rfl]
  have f : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ V
    · exact (((s x hx).continuousAt_fderiv (by simp)).comp (f := fun y => (b y,P y))
        (a.continuous.prodMk p.continuous).continuousAt).clm_apply
          (d.continuousAt.neg.prodMk_nhds continuousAt_const)
    apply (continuousAt_const (y := (0:ℝ))).congr
    filter_upwards [n.2.2 x hx,m.2.2 x hx] with y i j
    exact (nil y i j).symm
  have g : HasCompactSupport F := by
    refine HasCompactSupport.intro ((show IsCompact (tsupport N) from n.2.1).union m.2.1) ?_
    intro y hy
    exact nil y (image_eq_zero_of_notMem_tsupport (fun h => hy (.inl h)))
      (image_eq_zero_of_notMem_tsupport (fun h => hy (.inr h)))
  exact f.integrable_of_hasCompactSupport g

include m in
theorem separate (r : ContDiff ℝ ∞ R) (k : HasCompactSupport R) :
    J.defect H b N M R P = normal J H b P N M - shiftValue P R := by
  exact integral_sub (normalFinite a p s n m) (shiftFinite p r k)

end Reading
end Gravity.ClockRecursion
