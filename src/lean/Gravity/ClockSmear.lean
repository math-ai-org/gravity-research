module
public import Gravity.ClockConstraint

/-! Antisymmetrized pairing of the two Hamiltonian gradients. Zeroth
order terms cancel. Symmetry kills the product of first derivatives. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockKinetic
open MeasureTheory Filter Topology Set
open scoped ContDiff

def rate (A : I → I → Patch → ℝ) (B : I → Patch → ℝ) (Z N : Patch → ℝ) (x : Patch) :=
  Z x * N x + ∑ i, (B i x * partialD i N x -
    ∑ j, A i j x * partialD j (partialD i N) x)

theorem pairD {U : Set Patch} {N M : Patch → ℝ} (n : test U N) (m : test U M)
    (x : Patch) (i j : I) :
    partialD j (Y N M i) x =
      N x * partialD j (partialD i M) x + partialD j N x * partialD i M x -
      (M x * partialD j (partialD i N) x + partialD j M x * partialD i N x) := by
  have d {f} (h : test U f) : DifferentiableAt ℝ (partialD i f) x :=
    ((h.1.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const).differentiable one_ne_zero x
  have step := (((n.1.differentiable (by simp) x).hasFDerivAt.fun_mul
    (d m).hasFDerivAt).fun_sub ((m.1.differentiable (by simp) x).hasFDerivAt.fun_mul
      (d n).hasFDerivAt)).fderiv
  change fderiv ℝ (fun x => N x * partialD i M x - M x * partialD i N x) x (dir j) = _
  rw [step]
  simp [partialD]
  ring

theorem cancel (A : I → I → ℝ) (sym : ∀ i j, A i j = A j i) (u v : I → ℝ) :
    (∑ i, ∑ j, A i j * (u j * v i)) = ∑ i, ∑ j, A i j * (v j * u i) := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    by rw [sym j i,mul_comm (u i)]

variable {A : I → I → Patch → ℝ} {B : I → Patch → ℝ}
  {U : Set Patch} {N M : Patch → ℝ}

theorem rateFormula (Z : Patch → ℝ) (n : test U N) (m : test U M)
    (x : Patch) (sym : ∀ i j, A i j x = A j i x) :
    rate A B Z N x * M x - rate A B Z M x * N x =
      ∑ i, ((∑ j, A i j x * partialD j (Y N M i) x) - B i x * Y N M i x) := by
  have t := cancel (fun i j => A i j x) sym (fun i => partialD i N x) (fun i => partialD i M x)
  have y (i : I) : Y N M i x = N x * partialD i M x - M x * partialD i N x := rfl
  simp only [rate,pairD n m,y,add_mul,sub_mul,Finset.sum_mul,mul_add,mul_sub,
    Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [t]
  simp only [← Finset.sum_mul]
  have f (S : I → I → ℝ) (a : ℝ) :
      ∑ i, ∑ j, A i j x * (a*S i j) = (∑ i, ∑ j, A i j x * S i j)*a := by
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have g (S : I → ℝ) (a : ℝ) :
      ∑ i, B i x * (a*S i) = (∑ i, B i x * S i)*a := by
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [f (fun i j => partialD j (partialD i M) x) (N x),
    f (fun i j => partialD j (partialD i N) x) (M x),
    g (fun i => partialD i M x) (N x),g (fun i => partialD i N x) (M x)]
  ring

theorem rateIntegral (Z : Patch → ℝ) (n : test U N) (m : test U M)
    (sym : ∀ x i j, A i j x = A j i x)
    (a : ∀ x ∈ U, ∀ i j, ContinuousAt (A i j) x)
    (b : ∀ x ∈ U, ∀ i, ContinuousAt (B i) x) :
    (∫ x, rate A B Z N x * M x - rate A B Z M x * N x) = bracket A B N M := by
  have out (x : Patch) (hx : x ∉ U) (i : I) : Y N M i =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [n.2.2 x hx,m.2.2 x hx] with t ht mt
    simp [Y,lapsePair,ht,mt]
  have ad (i j : I) : Integrable (fun x => A i j x * partialD j (Y N M i) x) := by
    obtain ⟨d,c⟩ := regularY n m i
    apply Continuous.integrable_of_hasCompactSupport _ (c.fderiv_apply ℝ (dir j)).mul_left
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases h : x ∈ U
    · exact (a x h i j).mul (continuousD d j).continuousAt
    apply (continuousAt_const (y := (0:ℝ))).congr
    filter_upwards [(out x h i).eventuallyEq_nhds] with y hy
    simp [hy.fderiv_eq (𝕜 := ℝ)]
  have bd (i : I) : Integrable (fun x => B i x * Y N M i x) := by
    obtain ⟨d,c⟩ := regularY n m i
    apply Continuous.integrable_of_hasCompactSupport _ c.mul_left
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases h : x ∈ U
    · exact (b x h i).mul d.continuous.continuousAt
    apply (continuousAt_const (y := (0:ℝ))).congr
    filter_upwards [out x h i] with y hy
    simp [hy]
  have allA (i : I) := integrable_finsetSum Finset.univ (fun j _ => ad i j)
  simp_rw [fun x => rateFormula (B := B) Z n m x (sym x)]
  rw [integral_finsetSum _ (f := fun i x =>
    (∑ j, A i j x * partialD j (Y N M i) x) - B i x * Y N M i x) (fun i _ => (allA i).sub (bd i))]
  exact Finset.sum_congr rfl fun i _ => by
    rw [integral_sub (allA i) (bd i),integral_finsetSum _ (fun j _ => ad i j)]

end Gravity.ClockKinetic
