module
public import Gravity.ClockReadingCover

/-! Additivity in the first lapse for both sides of the displacement law. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion.Reading
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff
open Jet (smooth)

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {H : B → X → ℝ} {J : Prolongation B} {O U V : Set Patch}
  {N M L : Patch → ℝ} {P : Patch → X} {x : Patch}

theorem normalAdd {b : Patch → B} (a : ContDiff ℝ ∞ b) (p : ContDiff ℝ ∞ P)
    (s : ∀ y ∈ O, ContDiffAt ℝ ∞ (Function.uncurry H) (b y,P y))
    (n : test O N) (l : test O L) (m : test O M) :
    normal J H b P (N+L) M = normal J H b P N M + normal J H b P L M := by
  unfold normal
  rw [← integral_add (normalFinite a p s n m) (normalFinite a p s l m)]
  apply integral_congr_ae
  filter_upwards with y
  have e (v : Patch → X) :
      J.exchange (N + L) M v = J.exchange N M v + J.exchange L M v := by
    simp only [Prolongation.exchange,add_smul,map_add,smul_add]
    abel
  rw [e,Pi.add_apply,neg_add,← map_add]
  simp

theorem sumApply (a b : Patch →L[ℝ] ℝ) (v : Patch) : (a+b) v = a v + b v := rfl

theorem addY (n : smooth N) (l : smooth L) (i : I) : Y (N+L) M i = Y N M i + Y L M i := by
  funext y
  simp only [Y,lapsePair,Pi.add_apply,fderiv_add (n.differentiable (by simp) y)
    (l.differentiable (by simp) y),sumApply]
  ring

theorem addShift (g : Geometry) (n : smooth N) (l : smooth L) (m : smooth M) :
    g.shift (N+L) M = g.shift N M + g.shift L M := by
  funext y
  have e (i j) :
      g.cov (Y (N+L) M) y i j = g.cov (Y N M) y i j + g.cov (Y L M) y i j := by
    simp only [Geometry.cov,partialD,addY n l,
      fderiv_add ((Geometry.smoothY n m i).differentiable (by simp) y)
        ((Geometry.smoothY l m i).differentiable (by simp) y),
      sumApply,Pi.add_apply,mul_add,Finset.sum_add_distrib]
    ring
  funext k
  fin_cases k <;> simp [Geometry.shift,Geometry.encode,e,addY n l,mul_add,
    Finset.sum_add_distrib] <;> ring

theorem shiftAdd (g : Geometry) (p : ContDiff ℝ ∞ P) (n : test O N) (l : test O L) (m : test O M) :
    shiftValue P (g.shift (N+L) M) =
      shiftValue P (g.shift N M) + shiftValue P (g.shift L M) := by
  rw [addShift g n.1 l.1 m.1]
  unfold shiftValue
  rw [← integral_add (shiftFinite p (g.smoothShift n.1 m.1) (g.compactShift n.2.1 M))
    (shiftFinite p (g.smoothShift l.1 m.1) (g.compactShift l.2.1 M))]
  simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]

end Gravity.ClockRecursion.Reading
