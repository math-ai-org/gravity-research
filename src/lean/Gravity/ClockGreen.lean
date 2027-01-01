module
public import Gravity.ClockAdjoint

/-! Weak and pointwise forms of the normal-coordinate variation. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockKinetic
open MeasureTheory Filter Topology Set
open scoped ContDiff

namespace Jet
variable {L : I → Patch → ℝ} {Q : I → I → Patch → ℝ}

def differential (L : I → Patch → ℝ) (Q : I → I → Patch → ℝ)
    (N η : Patch → ℝ) :=
  ∑ i, ((∫ x, L i x * N x * partialD i η x) +
    ∑ j, ∫ x, Q i j x * N x * partialD i (partialD j η) x)

theorem transpose (l : ∀ i, smooth (L i)) (q : ∀ i j, smooth (Q i j))
    {N η : Patch → ℝ} (n : smooth N) (d : smooth η) (c : HasCompactSupport η) :
    differential L Q N η = ∫ x, adjoint L Q N x * η x := by
  have one (i : I) : smooth (L i * N) := (l i).mul n
  have two (i j : I) : smooth (Q i j * N) := (q i j).mul n
  have int {f : Patch → ℝ} (h : smooth f) : Integrable (fun x => f x * η x) :=
    (h.continuous.mul d.continuous).integrable_of_hasCompactSupport c.mul_left
  have a (i j : I) := int (pd (pd (two i j) i) j)
  have b (i : I) := int (pd (one i) i)
  have ab (i : I) := integrable_finsetSum Finset.univ (fun j _ => a i j)
  simp only [adjoint,sub_mul,Finset.sum_mul]
  rw [integral_finsetSum _ (f := fun i x =>
    (∑ j, partialD j (partialD i (Q i j * N)) x * η x) - partialD i (L i * N) x * η x)
    (fun i _ => (ab i).sub (b i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_sub (ab i) (b i),integral_finsetSum _ (fun j _ => a i j)]
  have h : (∫ x, L i x * N x * partialD i η x) =
      -∫ x, partialD i (L i * N) x * η x := green (one i) d c i
  simp only [h,greenTwice (q i _) d c n]
  abel

/-- A normal-coordinate variation is specified by the unintegrated
density differential. Its transpose is determined up to a multiple of N. -/
theorem euler (l : ∀ i, smooth (L i)) (q : ∀ i j, smooth (Q i j))
    (z : Patch) (normal : ∀ i j k, partialD k (Q i j) z = 0)
    (f : X → ℝ) (b c e : ℝ) (x : X) (u : I → ℝ)
    (jets : ∀ n H, evaluate L Q z n H =
      deriv (density b c e (velocity f x) (V f x) u n H) 0)
    {N : Patch → ℝ} (n : smooth N) :
    (∀ η, smooth η → HasCompactSupport η → differential L Q N η =
      ∫ y, adjoint L Q N y * η y) ∧
    adjoint L Q N z - N z * adjoint L Q 1 z =
      force f b c e x u (fun i => partialD i N z) (fun j i => partialD j (partialD i N) z) := by
  refine ⟨fun _ d h => transpose l q n d h,?_⟩
  rw [adjointRate l q N n z normal,jets]
  exact variation f b c e x u (fun i => partialD i N z) _

theorem coefficients (f : X → ℝ) (b c e : ℝ) (x : X) (u : I → ℝ) (z : Patch) :
    ∃ L : I → Patch → ℝ, ∃ Q : I → I → Patch → ℝ,
      (∀ i, smooth (L i)) ∧ (∀ i j, smooth (Q i j)) ∧
      (∀ i j k, partialD k (Q i j) z = 0) ∧
      ∀ n H, evaluate L Q z n H = deriv (density b c e (velocity f x) (V f x) u n H) 0 := by
  refine ⟨fun i _ => -firstOrder f c e x u i,fun i j _ => -R f b e j i x,
    fun _ => contDiff_const,fun _ _ => contDiff_const,?_,?_⟩
  · simp [partialD]
  intro n H
  have h := variation f b c e x u (-n) H
  rw [neg_neg,forceFormula] at h
  rw [h]
  simp only [evaluate,Finset.sum_add_distrib,neg_mul,Pi.neg_apply,mul_neg,
    Finset.sum_neg_distrib]
  rw [Finset.sum_comm (f := fun i j => R f b e j i x * H j i)]
  abel

end Jet
end Gravity.ClockKinetic
