module
public import Gravity.ClockCurvedIntegral

/-! Transpose the spatial part of the configuration differential.
The algebraic derivative is kept separate. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockKinetic.Jet
open MeasureTheory Filter Topology Set
open scoped ContDiff

def partialGrad (η : Patch → ℝ) (x : Patch) (i : I) := partialD i η x
def partialHess (η : Patch → ℝ) (x : Patch) (j i : I) := partialD j (partialD i η) x

theorem commute {η : Patch → ℝ} (d : smooth η) (i j : I) (x : Patch) :
    partialD j (partialD i η) x = partialD i (partialD j η) x := by
  have m := (d.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have a (i j : I) : partialD j (partialD i η) x =
      fderiv ℝ (fderiv ℝ η) x (dir j) (dir i) := by
    unfold partialD
    rw [(m.hasFDerivAt.clm_apply (hasFDerivAt_const _ _)).fderiv]
    simp
  rw [a,a]
  exact d.contDiffAt.isSymmSndFDerivAt (by simp) _ _

theorem integrateEvaluation {L : I → Patch → ℝ} {Q : I → I → Patch → ℝ}
    (l : ∀ i, smooth (L i)) (q : ∀ i j, smooth (Q i j))
    {N η : Patch → ℝ} (n : smooth N) (c : HasCompactSupport N)
    (d : smooth η) (h : HasCompactSupport η) :
    let f := fun x => N x * evaluate L Q x (partialGrad η x) (partialHess η x)
    Integrable f ∧ (∫ x, f x) = ∫ x, adjoint L Q N x * η x := by
  let a := fun i x => L i x * N x * partialD i η x
  let b := fun i j x => Q i j x * N x * partialD i (partialD j η) x
  have ia (i : I) : Integrable (a i) :=
    (((l i).continuous.mul n.continuous).mul (pd d i).continuous).integrable_of_hasCompactSupport
      c.mul_left.mul_right
  have ib (i j : I) : Integrable (b i j) :=
    (((q i j).continuous.mul n.continuous).mul (pd (pd d j) i).continuous).integrable_of_hasCompactSupport
      c.mul_left.mul_right
  have iab (i : I) : Integrable (fun x => a i x + ∑ j, b i j x) := (ia i).add (integrable_finsetSum Finset.univ (fun j _ => ib i j))
  have eq : (fun x => N x * evaluate L Q x (partialGrad η x) (partialHess η x)) =
      fun x => ∑ i, (a i x + ∑ j, b i j x) := by
    funext x
    simp only [evaluate,partialGrad,partialHess,Finset.mul_sum,mul_add,a,b]
    refine Finset.sum_congr rfl fun i _ => congrArg₂ (· + ·) (by ring) ?_
    exact Finset.sum_congr rfl fun j _ => by rw [commute d j i]; ring
  dsimp only
  rw [eq,← transpose l q n d h]
  refine ⟨integrable_finsetSum _ (fun i _ => iab i),?_⟩
  rw [integral_finsetSum Finset.univ (fun i _ => iab i), differential]
  exact Finset.sum_congr rfl fun i _ => by
    rw [integral_add (ia i) (integrable_finsetSum _ (fun j _ => ib i j)),
      integral_finsetSum _ (fun j _ => ib i j)]

end Gravity.ClockKinetic.Jet
