module
public import Gravity.TorusSmoothFamily
public import Gravity.TorusComposition

noncomputable section
@[expose] public section
namespace Gravity.TorusSmoothLift
open TorusSmoothFamily TorusParseval ScalarLocalization Filter Set
open scoped Topology ComplexInnerProductSpace ComplexConjugate ContDiff


variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : Torus → Point → F} {x : Point}

def assemble : C(Torus,Point →L[ℝ] F) →L[ℝ] (Point →L[ℝ] C(Torus,F)) :=
  (ContinuousLinearMap.compL ℝ Point C(Torus,Point) C(Torus,F)).flip
    (ContinuousLinearMap.const ℝ Torus : Point →L[ℝ] C(Torus,Point)) |>.comp TorusComposition.applyField

theorem estimate (a : Compatible f) (h : ∀ z, ContDiffAt ℝ 1 (f z) x)
    {ε : ℝ} (hε : 0 < ε) (z : Torus) :
    ∀ᶠ q : Point × Torus in 𝓝 (x,z),
      ‖f q.2 q.1 - f q.2 x - D f q.2 x (q.1 - x)‖ ≤ ε * ‖q.1 - x‖ := by
  apply lift z
  let u := fun q : Point × Patch => (q.1 + ((0:ℝ),q.2),x + ((0:ℝ),q.2))
  have l : Tendsto u (𝓝 (x,0)) (𝓝 (x,x)) := by
    simpa only [u,show ((0:ℝ),(0:Patch)) = (0:Point) from rfl,add_zero] using
      (show Continuous u by unfold u;fun_prop).tendsto (x,0)
  filter_upwards [l.eventually (TorusComposition.estimate (h z) hε)] with q hq
  simp only [a _ _ _,TorusSmoothFamily.next a _ _ _]
  simpa only [u,add_sub_add_right_eq_sub] using! hq

theorem derivative (a : Compatible f) (h : ∀ z, ContDiffAt ℝ 1 (f z) x) :
    HasFDerivAt (collect f) (assemble (collect (D f) x)) x := by
  apply HasFDerivAt.of_isLittleO
  apply Asymptotics.isLittleO_iff.mpr
  intro ε hε
  have all := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := x)
    (P := fun y z => ‖f z y - f z x - D f z x (y - x)‖ ≤ ε * ‖y - x‖)
    (fun z _ => estimate a h hε z)
  filter_upwards [near a h,all] with y hy e
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro z
  change ‖collect f y z - collect f x z - collect (D f) x z (y-x)‖ ≤ _
  rw [value a (fun z => (hy z).continuousAt),value a (fun z => (h z).continuousAt),
    value (TorusSmoothFamily.next a) (fun z => (h z).continuousAt_fderiv one_ne_zero)]
  exact e z (mem_univ _)

theorem finite (a : Compatible f) (h : ∀ z, ContDiffAt ℝ ∞ (f z) x) (n : ℕ) :
    ContDiffAt ℝ n (collect f) x := by
  induction n generalizing F with
  | zero =>
    refine contDiffAt_zero.mpr ⟨_,near a (fun z => (h z).of_le (by simp)),?_⟩
    exact fun y hy => (derivative a hy).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiffAt_succ_iff_hasFDerivAt]
    have dh (z : Torus) : ContDiffAt ℝ ∞ (D f z) x :=
      (h z).fderiv_right (by simp)
    have lin : ContDiff ℝ n (assemble (F := F)) := ContinuousLinearMap.contDiff _
    refine ⟨assemble ∘ collect (D f),
      ⟨_,near a (fun z => (h z).of_le (by simp)),fun _ hy => derivative a hy⟩,?_⟩
    exact lin.contDiffAt.comp x (ih (TorusSmoothFamily.next a) dh)

theorem smooth (a : Compatible f) (h : ∀ z, ContDiffAt ℝ ∞ (f z) x) :
    ContDiffAt ℝ ∞ (collect f) x := contDiffAt_infty.mpr (finite a h)

end Gravity.TorusSmoothLift
