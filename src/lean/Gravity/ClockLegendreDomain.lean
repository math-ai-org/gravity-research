module
public import Gravity.ClockLegendreNeighborhood

/-! Compactly supported velocities give admissible smooth momenta
for all sufficiently small scales, uniformly on the segment to rest. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
variable [FiniteDimensional ℝ B] {H : B → X → ℝ} {W : Set (B × X)} {b : Patch → B}

structure Domain (H : B → X → ℝ) (W : Set (B × X)) (b : Patch → B) : Prop where
  opened : IsOpen W
  interior : ∀ x, (b x,0) ∈ W
  regular : ∀ x, Regular H (b x)
  smooth : ContDiffOn ℝ ∞ (Function.uncurry H) W

def admissibleAt (H : B → X → ℝ) (W : Set (B × X)) (p : B × X) :=
  ContDiffAt ℝ ∞ (recoverMap H) p ∧
  momentum (H p.1) (inverse (H p.1) p.2) = p.2 ∧
  (∀ t ∈ Icc (-1:ℝ) 2, (p.1,t • inverse (H p.1) p.2) ∈ W) ∧
  DifferentiableAt ℝ (lag H) p ∧
  (∀ v : B × X, fderiv ℝ (lag H) p v =
      (∑ j, inverse (H p.1) p.2 j * v.2 j) -
        fderiv ℝ (Function.uncurry H) (recoverMap H p) (v.1,0))

theorem uniformNear (h : Domain H W b) (x : Patch) :
    ∀ᶠ p in 𝓝 (b x,(0:X)), admissibleAt H W p := by
  have a := h.regular x
  have sm := smoothBranchNear a (by
    filter_upwards [h.opened.mem_nhds (h.interior x)] with p hp
    exact h.smooth.contDiffAt (h.opened.mem_nhds hp))
  obtain ⟨i,r⟩ := parameterInverse a
  have t : Tendsto (recoverMap H) (𝓝 (b x,0)) (𝓝 (b x,0)) := by
    simpa only [recoverZero a] using i.continuousAt.tendsto
  have inside := (isCompact_Icc (a := (-1:ℝ)) (b := 2)).eventually_forall_of_forall_eventually
    (x₀ := (b x,(0:X))) (P := fun p t => (p.1,t • p.2) ∈ W) (by
      intro s _
      have l : Continuous (fun p : (B × X) × ℝ => (p.1.1,p.2 • p.1.2)) := by fun_prop
      exact (l.tendsto ((b x,0),s)).eventually (h.opened.eventually_mem (by
        simpa using h.interior x)))
  filter_upwards [sm,r,t.eventually inside,legendreDifferential a,
    ((smoothLagrangian a).of_le (show 1 ≤ ∞ by simp)).eventually (by simp)] with p u e k d f
  exact ⟨u,e,k,f.differentiableAt one_ne_zero,d⟩

def prepared (H : B → X → ℝ) (b : Patch → B) (v : Patch → X) (s : ℝ) (x : Patch) :=
  inverse (H (b x)) (s • v x)

theorem prepare (h : Domain H W b) (d : ContDiff ℝ ∞ b)
    {v : Patch → X} (a : ContDiff ℝ ∞ v) (c : HasCompactSupport v) :
    ∀ᶠ t in 𝓝 (0:ℝ), ContDiff ℝ ∞ (prepared H b v t) ∧ HasCompactSupport (prepared H b v t) ∧
      ∀ x, admissibleAt H W (b x,t • v x) := by
  have compact : IsCompact (tsupport v) := c
  have out (x : Patch) (hx : x ∉ tsupport v) : v x = 0 := image_eq_zero_of_notMem_tsupport hx
  have all := compact.eventually_forall_of_forall_eventually
    (x₀ := (0:ℝ)) (P := fun t x => admissibleAt H W (b x,t • v x)) (by
      intro x _
      have l : Continuous (fun p : ℝ × Patch => (b p.2,p.1 • v p.2)) :=
        (d.continuous.comp continuous_snd).prodMk (continuous_fst.smul (a.continuous.comp continuous_snd))
      have m : Tendsto (fun p : ℝ × Patch => (b p.2,p.1 • v p.2)) (𝓝 (0,x)) (𝓝 (b x,0)) := by
        simpa using l.tendsto (0,x)
      exact m.eventually (uniformNear h x))
  filter_upwards [all] with t ht
  have reg (x : Patch) : admissibleAt H W (b x,t • v x) := by
    by_cases g : x ∈ tsupport v
    · exact ht x g
    rw [out x g,smul_zero]
    exact (uniformNear h x).self_of_nhds
  refine ⟨contDiff_iff_contDiffAt.mpr fun x => ?_,HasCompactSupport.intro compact ?_,reg⟩
  · have sm : ContDiff ℝ ∞ (fun y => (b y,t • v y)) := d.prodMk (by fun_prop)
    exact ((reg x).1.comp x sm.contDiffAt).snd
  intro x hx
  have r := h.regular x
  rw [prepared,out x hx,smul_zero]
  exact (localBranch r.analytic r.even r.hessian).2.1

end Gravity.ClockRecursion
