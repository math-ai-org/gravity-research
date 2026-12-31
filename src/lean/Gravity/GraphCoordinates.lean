module
public import Gravity.GraphState
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Delete one dependent probability, retaining zero padding for
the unused labels. The resulting coordinates have a smooth decoder. -/
noncomputable section
@[expose] public section
namespace Gravity.GraphCoordinates
open GraphLog GraphHeat GraphState
open scoped Matrix.Norms.Operator
open scoped ContDiff

variable {ι : Type} [Fintype ι]

theorem matrix {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    {F : E → Mat ι} {n : WithTop ℕ∞}
    (h : ∀ i j, ContDiffAt ℝ n (fun y => F y i j) x) : ContDiffAt ℝ n F x :=
  (Matrix.ofLinearEquiv ℝ (α := ℝ) (m := ι) (n := ι)).toContinuousLinearEquiv.contDiff.contDiffAt.comp x
    (f := fun y i j => F y i j) (contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr (h i))

variable [LinearOrder ι]

def independent (r : ι) (l : Label ι) := l.1 ≤ l.2 ∧ l ≠ (r,r)
instance (r : ι) (l : Label ι) : Decidable (independent r l) := by unfold independent; infer_instance

def coords (r : ι) (C : Mat ι) (l : Label ι) := if independent r l then prob C l else 0

def restore (r : ι) (p : Label ι → ℝ) (l : Label ι) :=
  if l = (r,r) then 1 - ∑ k, p k else p l

theorem missing (r : ι) {C : Mat ι} (c : Valid C) : restore r (coords r C) = prob C := by
  have e (l : Label ι) : coords r C l = prob C l - if l = (r,r) then prob C (r,r) else 0 := by
    by_cases a : l = (r,r)
    · subst l; simp [coords,independent]
    rcases le_or_gt l.1 l.2 with h|h
    · simp [coords,independent,h,a]
    simp [coords,independent,h.not_ge,a,prob,mass,h.ne',h.not_gt]
  funext l
  unfold restore
  split
  · subst l
    simp [e,Finset.sum_sub_distrib,total c]
  · rw [e]; simp [*]

def half (p : Label ι → ℝ) (l : Label ι) := if l.1 = l.2 then p l else p l / 2

def fromMass (m : Label ι → ℝ) (x y : ι) :=
  ∑ l, if (x = l.1 ∨ x = l.2) ∧ (y = l.1 ∨ y = l.2) then m l else 0

def reduced (r : ι) (p : Label ι → ℝ) : Mat ι := Matrix.of (fromMass (half (restore r p)))

theorem left (r : ι) {C : Mat ι} (c : Valid C) : reduced r (coords r C) = C := by
  have e : half (prob C) = mass C := by
    funext l; unfold half prob; split <;> ring
  ext i j
  rw [reduced,missing r c,e]
  exact marginal c i j

theorem decode (r : ι) (p : Label ι → ℝ) : ContDiffAt ℝ ∞ (reduced r) p := by
  apply matrix
  intro i j
  simp only [reduced,Matrix.of_apply,fromMass]
  apply ContDiffAt.sum
  intro l _
  by_cases a : (i = l.1 ∨ i = l.2) ∧ (j = l.1 ∨ j = l.2)
  · simp only [ite_eq_left a,half,restore]
    by_cases b : l.1 = l.2 <;> by_cases d : l = (r,r) <;> simp only [b,d,ite_true,
      ite_false] <;> fun_prop
  · simp only [a,ite_false]; fun_prop

theorem massSmooth (C : Mat ι) (l : Label ι) :
    ContDiffAt ℝ ∞ (fun A : Mat ι => mass A l) C := by
  by_cases a : l.1 = l.2
  · simp only [mass,a,ite_true]
    change ContDiffAt ℝ ∞ (fun A => 2 * entry l.2 l.2 A - ∑ j, entry l.2 j A) C
    fun_prop
  by_cases b : l.1 < l.2
  · simp only [mass,a,b,ite_false,ite_true]; exact (entry l.1 l.2).contDiff.contDiffAt
  simp only [mass,a,b,ite_false]
  fun_prop

theorem encode (r : ι) (C : Mat ι) : ContDiffAt ℝ ∞ (coords r) C := by
  apply contDiffAt_pi.mpr
  intro l
  by_cases h : independent r l
  · by_cases a : l.1 = l.2
    · simp only [coords,h,ite_true,prob,ite_eq_left a]
      exact massSmooth C l
    simp only [coords,h,ite_true,prob,a,ite_false]
    exact contDiffAt_const.mul (massSmooth C l)
  simp only [coords,h,ite_false]
  fun_prop

theorem waveSmooth (t : ℝ) : ContDiffAt ℝ ∞ wave t := by
  unfold wave
  rw [Complex.exp_eq_exp_ℂ]
  exact (GraphLog.smooth _).comp t (f := fun r : ℝ => -Complex.ofRealCLM r * Complex.I) (by fun_prop)

theorem stateSmooth {C : Mat ι} (c : Valid C) (θ : Label ι → ℝ) (i : ι) (l : Label ι) :
    ContDiffAt ℝ ∞ (fun x : Mat ι × (Label ι → ℝ) => state x.1 x.2 i l) (C,θ) := by
  by_cases h : i = l.1 ∨ i = l.2
  · simp only [state,h,ite_true]
    rcases le_or_gt l.1 l.2 with a|a
    · exact (Complex.ofRealCLM.contDiff.contDiffAt.comp (C,θ) (((massSmooth C l).sqrt
        (pos c a).ne').comp (C,θ) (f := Prod.fst) contDiffAt_fst)).mul
        ((waveSmooth (θ l)).comp (C,θ) (f := fun x : Mat ι × (Label ι → ℝ) => x.2 l) (by fun_prop))
    simp [mass,a.ne',a.not_gt]
    fun_prop
  simp only [state,h,ite_false]
  fun_prop

end Gravity.GraphCoordinates
