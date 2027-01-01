module
public import Gravity.ClockJet
/-! Adjoint of a second-order scalar variation. The varying principal
coefficient is kept through both integrations by parts. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockKinetic
open MeasureTheory Filter Topology Set
open scoped ContDiff

namespace Jet

def smooth (f : Patch → ℝ) := ContDiff ℝ ∞ f

theorem pd {f : Patch → ℝ} (h : smooth f) (i : I) : smooth (partialD i f) :=
  (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem product {f g : Patch → ℝ} (h : smooth f) (u : smooth g) (i : I) (x : Patch) :
    partialD i (f*g) x = f x * partialD i g x + g x * partialD i f x := by
  have m := (h.differentiable (by simp) x).hasFDerivAt.mul (u.differentiable (by simp) x).hasFDerivAt
  simp [partialD,m.fderiv]

theorem second {f g : Patch → ℝ} (h : smooth f) (u : smooth g) (i j : I) (x : Patch) :
    partialD j (partialD i (f*g)) x =
      f x * partialD j (partialD i g) x + partialD j f x * partialD i g x +
      g x * partialD j (partialD i f) x + partialD j g x * partialD i f x := by
  have eq : partialD i (f*g) = f * partialD i g + g * partialD i f := funext (product h u i)
  have df : smooth (f * partialD i g) := h.mul (pd u i)
  have dg : smooth (g * partialD i f) := u.mul (pd h i)
  have d := (df.differentiable (by simp) x).hasFDerivAt.add (dg.differentiable (by simp) x).hasFDerivAt
  rw [eq]
  change fderiv ℝ _ x (dir j) = _
  rw [d.fderiv]
  have sum (A B : Patch →L[ℝ] ℝ) : (A+B) (dir j) = A (dir j) + B (dir j) := rfl
  rw [sum]
  change partialD j (f * partialD i g) x + partialD j (g * partialD i f) x = _
  rw [product h (pd u i),product u (pd h i)]
  ring

theorem green {f g : Patch → ℝ} (h : smooth f) (u : smooth g) (c : HasCompactSupport g)
    (i : I) :
    (∫ x, f x * partialD i g x) = -∫ x, partialD i f x * g x := by
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := f) (g := g) (v := dir i)
    (((pd h i).continuous.mul u.continuous).integrable_of_hasCompactSupport c.mul_left)
    ((h.continuous.mul (pd u i).continuous).integrable_of_hasCompactSupport
      (c.fderiv_apply ℝ (dir i)).mul_left)
    ((h.continuous.mul u.continuous).integrable_of_hasCompactSupport c.mul_left)
    (fun x _ => h.differentiable (by simp) x)
    (fun x _ => u.differentiable (by simp) x)

theorem greenTwice {f g N : Patch → ℝ} (h : smooth f) (u : smooth g) (c : HasCompactSupport g)
    (n : smooth N) (i j : I) :
    (∫ x, f x * N x * partialD i (partialD j g) x) =
      ∫ x, partialD j (partialD i (f*N)) x * g x := by
  exact (green (f := f*N) (h.mul n) (pd u j) (c.fderiv_apply ℝ (dir j)) i).trans
    (by rw [green (pd (show smooth (f*N) from h.mul n) i) u c j,neg_neg])

/-- The coefficient's second derivative only multiplies N itself. -/
theorem principal {f N : Patch → ℝ} (h : smooth f) (n : smooth N) (i j : I)
    {x : Patch} (normal : ∀ k, partialD k f x = 0) :
    partialD j (partialD i (f*N)) x - N x * partialD j (partialD i f) x =
      f x * partialD j (partialD i N) x := by
  rw [second h n,normal,normal]
  ring

def adjoint (L : I → Patch → ℝ) (Q : I → I → Patch → ℝ) (N : Patch → ℝ) (x : Patch) :=
  ∑ i, ((∑ j, partialD j (partialD i (Q i j * N)) x) - partialD i (L i * N) x)

def evaluate (L : I → Patch → ℝ) (Q : I → I → Patch → ℝ)
    (x : Patch) (n : I → ℝ) (H : Matrix3) :=
  ∑ i, (L i x * n i + ∑ j, Q i j x * H j i)

theorem adjointRate {L : I → Patch → ℝ} {Q : I → I → Patch → ℝ}
    (l : ∀ i, smooth (L i)) (q : ∀ i j, smooth (Q i j)) (N : Patch → ℝ) (n : smooth N)
    (x : Patch) (normal : ∀ i j k, partialD k (Q i j) x = 0) :
    adjoint L Q N x - N x * adjoint L Q 1 x = evaluate L Q x
      (fun i => -partialD i N x) (fun j i => partialD j (partialD i N) x) := by
  simp only [adjoint,evaluate,mul_one,Finset.mul_sum,← Finset.sum_sub_distrib,mul_sub]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [product (l i) n]
  have a : (∑ j, partialD j (partialD i (Q i j * N)) x) -
      (∑ j, N x * partialD j (partialD i (Q i j)) x) =
      ∑ j, Q i j x * partialD j (partialD i N) x := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => principal (q i j) n i j (normal i j)
  linarith

end Jet
end Gravity.ClockKinetic
