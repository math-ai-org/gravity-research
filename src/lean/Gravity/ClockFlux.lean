module
public import Gravity.ClockLocal
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! Integration by parts for the lapse bracket. The coefficients are
coordinate densities, so the divergence here uses Lebesgue measure. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockKinetic
open MeasureTheory Filter Topology Set
open scoped ContDiff

def dir (j : I) : Patch := EuclideanSpace.single j 1

def partialD (j : I) (g : Patch → ℝ) (x : Patch) := fderiv ℝ g x (dir j)

def Y (N M : Patch → ℝ) (i : I) (x : Patch) := lapsePair N M x i

theorem regularY {U : Set Patch} {N M : Patch → ℝ} (n : test U N) (m : test U M) (i : I) :
    ContDiff ℝ 1 (Y N M i) ∧ HasCompactSupport (Y N M i) := by
  change ContDiff ℝ 1 (N * partialD i M - M * partialD i N) ∧ HasCompactSupport
    (N * partialD i M - M * partialD i N)
  have pd {f} (h : test U f) : ContDiff ℝ 1 (partialD i f) :=
    (h.1.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const
  exact ⟨((n.1.of_le (by simp)).mul (pd m)).sub ((m.1.of_le (by simp)).mul (pd n)),
    n.2.1.mul_right.sub m.2.1.mul_right⟩

def divergence (A : I → I → Patch → ℝ) (B : I → Patch → ℝ) (x : Patch) (i : I) :=
  (∑ j, partialD j (A i j) x) + B i x

def bracket (A : I → I → Patch → ℝ) (B : I → Patch → ℝ) (N M : Patch → ℝ) :=
  ∑ i, ((∑ j, ∫ x, A i j x * partialD j (Y N M i) x) - ∫ x, B i x * Y N M i x)

variable {A : I → I → Patch → ℝ} {B : I → Patch → ℝ}

theorem continuousD {f : Patch → ℝ} (h : ContDiff ℝ 1 f) (j : I) :
    Continuous (partialD j f) :=
  (h.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem continuousDiv (a : ∀ i j, ContDiff ℝ 1 (A i j)) (b : ∀ i, Continuous (B i)) (i : I) :
    Continuous (fun x => divergence A B x i) :=
  (continuous_finsetSum _ (fun j _ => continuousD (a i j) j)).add (b i)

theorem parts (a : ∀ i j, ContDiff ℝ 1 (A i j)) (b : ∀ i, Continuous (B i))
    {U : Set Patch} {N M : Patch → ℝ} (n : test U N) (m : test U M) :
    bracket A B N M = -smear (divergence A B) N M := by
  have int (i : I) {f : Patch → ℝ} (h : Continuous f) :
      Integrable (fun x => f x * Y N M i x) :=
    (h.mul (regularY n m i).1.continuous).integrable_of_hasCompactSupport
      (regularY n m i).2.mul_left
  have step (i j : I) : (∫ x, A i j x * partialD j (Y N M i) x) =
      - ∫ x, partialD j (A i j) x * Y N M i x := by
    obtain ⟨h,c⟩ := regularY n m i
    exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (v := dir j) (f := A i j) (g := Y N M i) (int i (continuousD (a i j) j))
      (((a i j).continuous.mul (continuousD h j)).integrable_of_hasCompactSupport
        (c.fderiv_apply ℝ (dir j)).mul_left) (int i (a i j).continuous)
      (fun x _ => (a i j).differentiable one_ne_zero x)
      (fun x _ => h.differentiable one_ne_zero x)
  have id : smear (divergence A B) N M =
      ∫ x, ∑ i, divergence A B x i * Y N M i x := by simp only [smear, Y, mul_comm]
  rw [id, integral_finsetSum _ (fun i _ => int i (continuousDiv a b i)), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [step, Finset.sum_neg_distrib, divergence, add_mul, Finset.sum_mul]
  have h := fun j (_ : j ∈ Finset.univ) => int i (continuousD (a i j) j)
  rw [integral_add (integrable_finsetSum _ h) (int i (b i)), integral_finsetSum _ h]
  ring

theorem divergence_zero (a : ∀ i j, ContDiff ℝ 1 (A i j)) (b : ∀ i, Continuous (B i))
    {U : Set Patch} (op : IsOpen U)
    (weak : ∀ N M, test U N → test U M → bracket A B N M = 0)
    {x : Patch} (hx : x ∈ U) (i : I) : divergence A B x i = 0 := by
  apply weakLocal op (fun k => (continuousDiv a b k).continuousOn) _ hx i
  intro N M n m
  exact neg_eq_zero.mp ((parts a b n m).symm.trans (weak N M n m))

end Gravity.ClockKinetic
