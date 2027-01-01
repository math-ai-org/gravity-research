module
public import Gravity.ClockPrincipalAdjoint

/-! Move both spatial derivatives off the velocity before localizing. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff
open Jet (smooth adjoint partialGrad partialHess evaluate)
variable {L : I → Patch → ℝ} {Q : I → I → Patch → ℝ} {N M : Patch → ℝ}

def applied (L : I → Patch → ℝ) (Q : I → I → Patch → ℝ) (η : Patch → ℝ) (x : Patch) :=
  evaluate L Q x (partialGrad η x) (partialHess η x)

theorem continuousAdjoint (l : ∀ i, smooth (L i)) (q : ∀ i j, smooth (Q i j))
    (n : smooth N) : Continuous (adjoint L Q N) := by
  have a (i : I) : smooth (L i * N) := (l i).mul n
  have b (i j : I) : smooth (Q i j * N) := (q i j).mul n
  exact continuous_finsetSum _ fun i _ => (continuous_finsetSum _ fun j _ =>
    (Jet.pd (Jet.pd (b i j) i) j).continuous).sub (Jet.pd (a i) i).continuous

def tested (L : I → Patch → ℝ) (Q : I → I → Patch → ℝ) (N M η : Patch → ℝ) (x : Patch) :=
  M x * applied L Q (N*η) x - N x * applied L Q (M*η) x

theorem transposePair (l : ∀ i, smooth (L i)) (q : ∀ i j, smooth (Q i j))
    (s : ∀ i j, Q i j = Q j i) (n : test univ N) (m : test univ M)
    {η : Patch → ℝ} (a : smooth η) :
    Integrable (tested L Q N M η) ∧
    Integrable (fun x => transport L Q (Y N M) x * η x) ∧
    (∫ x, tested L Q N M η x) = ∫ x, transport L Q (Y N M) x * η x := by
  have na : smooth (N*η) := n.1.mul a
  have ma : smooth (M*η) := m.1.mul a
  obtain ⟨i,e⟩ := Jet.integrateEvaluation l q m.1 m.2.1 na n.2.1.mul_right
  obtain ⟨j,f⟩ := Jet.integrateEvaluation l q n.1 n.2.1 ma m.2.1.mul_right
  have u : Integrable (fun x => adjoint L Q M x * (N*η) x) :=
    ((continuousAdjoint l q m.1).mul na.continuous).integrable_of_hasCompactSupport
      n.2.1.mul_right.mul_left
  have v : Integrable (fun x => adjoint L Q N x * (M*η) x) :=
    ((continuousAdjoint l q n.1).mul ma.continuous).integrable_of_hasCompactSupport
      m.2.1.mul_right.mul_left
  have h : (fun x => transport L Q (Y N M) x * η x) =
      fun x => adjoint L Q M x * (N*η) x - adjoint L Q N x * (M*η) x := by
    funext x
    rw [← antisymmetric l q s n m]
    simp only [Pi.mul_apply]
    ring
  refine ⟨i.sub j,?_,?_⟩
  · rw [h]
    exact u.sub v
  rw [h]
  unfold tested applied
  rw [integral_sub i j,e,f,integral_sub u v]

end Gravity.ClockRecursion
