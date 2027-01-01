module
public import Gravity.ClockDirections

/-! Reconstruct the momentum Jacobian from plane solutions. The diagonal
entries are coupled by waves in the sum and difference directions. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockKinetic
open MeasureTheory Filter Topology Set
open scoped ContDiff
namespace Plane

theorem contractUnit (j : I) (x : X) (i : I) : contract (unit j) x i = x (slot i j) := by
  simp [contract,unit,Pi.single_apply]

theorem zeroPlane (D : I → X →L[ℝ] ℝ) (w : I → ℝ) (S : X) :
    (∑ j, D j (w j • S)) = ∑ j, w j * D j S := by simp

theorem planeJacobian (D : I → I → X →L[ℝ] ℝ) (sym : ∀ i j, D i j = D j i)
    (silent : ∀ w, available w → ∀ S, (∀ i, contract w S i = 0) →
      ∀ i, ∑ j, D i j (w j • S) = 0) :
    ∀ i j S, D i j S = D 0 0 (E 0 0) * S (slot i j) := by
  have col (i j : I) (S : X) (hz : ∀ k, S (slot k j) = 0) : D i j S = 0 := by
    have t := silent _ (availUnit j) S (by simpa only [contractUnit] using hz) i
    rw [zeroPlane] at t
    simpa [unit,Pi.single_apply] using t
  have factor (i j : I) (S : X) : D i j S = ∑ k, S (slot k j) * D i j (E k j) := by
    have h := col i j (S - ∑ k, S (slot k j) • E k j) (by
      intro a
      simp [Finset.sum_apply,E,column])
    simpa [map_sub,map_sum,sub_eq_zero] using h
  have off (i j k : I) (ne : i ≠ j) (hk : k ≠ i) : D i j (E k j) = 0 := by
    rw [sym]
    exact col _ _ _ (disjoint hk ne.symm)
  have pair (i j : I) (ne : i ≠ j) (r : ℝ) (r2 : r^2 = 1) :
      D i i (E i i) - r * D i i (E i j) = D i j (E i j) := by
    let S := E i i + E j j - r • E i j
    have t (k : I) : contract (mix i j r) S k = 0 := by
      have a : E i j (slot k i) = unit j k := by
        unfold E
        rw [swap i j,column]
        simp [unit, Pi.single_apply]
      have b : E i j (slot k j) = unit i k := by simp [E,column,unit,Pi.single_apply]
      rw [mixContract]
      simp [S,diagColumn,ne,ne.symm,a,b]
      linarith [congrArg (fun s => s * unit i k) r2]
    have h := silent _ (availMix ne r) S t i
    rw [zeroPlane] at h
    have val : D i i S + r * D i j S = 0 := by
      simpa [mix,unit,Pi.single_apply,add_mul,mul_ite,ite_mul,Finset.sum_add_distrib] using h
    have a := col i i (E j j) (disjoint ne.symm ne.symm)
    have b := col i j (E i i) (disjoint ne ne)
    have c := off i j j ne ne.symm
    simp only [S,map_sub,map_add,map_smul,smul_eq_mul,a,b,c] at val
    linarith [congrArg (fun s => s * D i j (E i j)) r2]
  have diag (i j : I) (ne : i ≠ j) :
      D i i (E i j) = 0 ∧ D i i (E i i) = D i j (E i j) := by
    have p := pair i j ne 1 (by norm_num)
    have m := pair i j ne (-1) (by norm_num)
    constructor <;> linarith
  have shared (i j : I) : D i j (E i j) = D i i (E i i) := by
    by_cases hi : i = j
    · subst j; rfl
    exact (diag i j hi).2.symm
  intro i j S
  rw [factor, Finset.sum_eq_single i]
  · have h : D i i (E i i) = D 0 0 (E 0 0) := by
      rw [← shared i 0, ← shared 0 i, sym i 0, show E i 0 = E 0 i by unfold E; rw [swap]]
    rw [shared,h,mul_comm]
  · intro k _ hk
    by_cases h : i = j
    · subst j
      rw [show E k i = E i k by unfold E; rw [swap],(diag i k hk.symm).1,mul_zero]
    rw [off i j k h hk,mul_zero]
  · simp

end Plane
end Gravity.ClockKinetic
