module
public import Gravity.ClockWaveTheorem

/-! First variations on a spatial slice. The mixed derivative below
commutes variation with an actual spatial derivative of a field. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion.Space
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff Matrix Matrix.Norms.Operator
open Potential
open Jet (smooth Triple Quad)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g : Patch → E} {x : Patch} {F : E → ℝ}

def delta (F : E → ℝ) (f g : Patch → E) (x : Patch) :=
  fderiv ℝ F (f x) (g x)

def step (i : I) (f : Patch → E) (x : Patch) := fderiv ℝ f x (dir i)

theorem line (h : DifferentiableAt ℝ F (f x)) (g : Patch → E) :
    HasDerivAt (fun t : ℝ => F (f x + t • g x)) (delta F f g x) 0 := by
  have a : HasDerivAt (fun t : ℝ => f x + t • g x) (g x) 0 := by
    simpa using! ((hasDerivAt_id' (0:ℝ)).smul_const (g x)).const_add (f x)
  exact h.hasFDerivAt.comp_hasDerivAt_of_eq 0 a (by simp)

theorem chainStep (h : DifferentiableAt ℝ F (f x)) (s : DifferentiableAt ℝ f x) (i : I) :
    partialD i (fun y => F (f y)) x = fderiv ℝ F (f x) (step i f x) :=
  congrArg (fun L : Patch →L[ℝ] ℝ => L (dir i)) (h.hasFDerivAt.comp x s.hasFDerivAt).fderiv

theorem commute (h : ContDiffAt ℝ ∞ F (f x)) (s : DifferentiableAt ℝ f x)
    (d : DifferentiableAt ℝ g x) (i : I) :
    HasDerivAt (fun t : ℝ => partialD i (fun y => F (f y + t • g y)) x)
      (partialD i (delta F f g) x) 0 := by
  have a : HasDerivAt (fun t : ℝ => f x + t • g x) (g x) 0 := by
    simpa using! ((hasDerivAt_id' (0:ℝ)).smul_const (g x)).const_add (f x)
  have b : HasDerivAt (fun t : ℝ => step i f x + t • step i g x) (step i g x) 0 := by
    simpa using! ((hasDerivAt_id' (0:ℝ)).smul_const (step i g x)).const_add (step i f x)
  have k := (h.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have l := (k.hasFDerivAt.comp_hasDerivAt_of_eq 0 a (by simp)).clm_apply b
  have e := (k.hasFDerivAt.comp x s.hasFDerivAt).clm_apply d.hasFDerivAt
  simp only [Function.comp_def] at e
  unfold partialD delta
  rw [e.fderiv]
  change HasDerivAt _ (fderiv ℝ F (f x) (step i g x) +
    fderiv ℝ (fderiv ℝ F) (f x) (step i f x) (g x)) 0
  have u := (h.isSymmSndFDerivAt (by simp)).eq (step i f x) (g x)
  simp only [zero_smul,add_zero,Function.comp_def] at l
  rw [u,add_comm]
  apply l.congr_of_eventuallyEq
  have v : ∀ᶠ t : ℝ in 𝓝 0, ContDiffAt ℝ 1 F (f x + t • g x) := by
    have k' := (h.of_le (m := 1) (by simp)).eventually (by simp)
    exact a.continuousAt.eventually (by simpa using k')
  filter_upwards [v] with t ht
  have m := (s.hasFDerivAt.add (d.hasFDerivAt.const_smul t))
  have r := (ht.differentiableAt (by simp)).hasFDerivAt.comp x m
  simpa [Function.comp_def,step] using congrArg (fun L : Patch →L[ℝ] ℝ => L (dir i)) r.fderiv

end Gravity.ClockRecursion.Space
