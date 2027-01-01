module
public import Gravity.ClockDensity

/-! Coordinate and two-coordinate waves suffice. Each has a transverse
trace-free momentum direction and a longitudinal compensator. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockKinetic
open MeasureTheory Filter Topology Set
open scoped ContDiff
namespace Plane

def unit (i : I) : I → ℝ := Pi.single i 1
def mix (i j : I) (r : ℝ) : I → ℝ := unit i + r • unit j
def E (i j : I) := axis (slot i j)

theorem third {i j : I} (ne : i ≠ j) : ∃ k : I, k ≠ i ∧ k ≠ j := by
  revert i j
  decide

theorem traceBasis (i j : I) : trP (E i j) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [E,trP,axis,slot,Pi.single_apply]

theorem scalarBasis (i j : I) : E i j 6 = 0 := by
  have h : slot i j ≠ 6 := by revert i j; decide
  simp [E,axis,h.symm]

theorem disjoint {i j k : I} (hi : i ≠ k) (hj : j ≠ k) (s : I) : E i j (slot s k) = 0 := by
  have h : slot s k ≠ slot i j := by revert i j k s; decide
  simp [E,axis,h]

theorem diagColumn (i j s : I) :
    E i i (slot s j) = if i = j then unit i s else 0 := by
  by_cases h : i = j
  · subst j
    simp [E,column,unit,Pi.single_apply]
  · simp [disjoint h h,h]

theorem mixContract (i j s : I) (r : ℝ) (x : X) :
    contract (mix i j r) x s = x (slot s i) + r*x (slot s j) := by
  simp [contract,mix,unit,Pi.single_apply,add_mul,Finset.sum_add_distrib,mul_ite,ite_mul]

theorem availMix {i j : I} (ne : i ≠ j) (r : ℝ) : available (mix i j r) := by
  obtain ⟨k,ki,kj⟩ := third ne
  let l := E i i + E j j - (2:ℝ) • E k k
  let h := r • E i k - E j k
  have tr (x y : X) : trP (x-y) = trP x - trP y := by simp [trP]; ring
  have tm (x : X) (u : ℝ) : trP (u • x) = u*trP x := by simp [trP]; ring
  have t : trP (E i i + E j j) = trP (E i i) + trP (E j j) := by simp [trP]; ring
  have hi (s : I) : E i k (slot s i) = unit k s := by
    unfold E
    rw [swap i k, column]
    simp [unit,Pi.single_apply]
  have hj (s : I) : E j k (slot s j) = unit k s := by
    unfold E
    rw [swap j k, column]
    simp [unit,Pi.single_apply]
  refine ⟨?_, ⟨l,?_,?_,?_⟩, h,⟨?_,?_,?_⟩,?_⟩
  · have a := Finset.single_le_sum (f := fun s => mix i j r s ^ 2)
      (fun s _ => sq_nonneg _) (Finset.mem_univ i)
    have b : mix i j r i = 1 := by simp [mix,unit,ne]
    rw [b] at a
    unfold norm2
    linarith
  · simp [l,scalarBasis]
  · norm_num [l,tr,t,tm,traceBasis]
  · intro s
    rw [mixContract]
    simp [l,diagColumn,ki,kj,ne,ne.symm,mix]
  · simp [h,scalarBasis]
  · simp [h,tr,tm,traceBasis,ki.symm,kj.symm]
  · intro s
    rw [mixContract]
    simp [h,hi,hj,disjoint ne kj,disjoint ne.symm ki]
  · intro z
    have d := congrFun z (slot j k)
    simp [h,E,column,ne.symm] at d

theorem availUnit (i : I) : available (unit i) := by
  obtain ⟨j,ne⟩ := exists_ne i
  simpa [mix] using availMix ne.symm 0

end Plane
end Gravity.ClockKinetic
