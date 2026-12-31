module
public import Gravity.TorusCoordinates
public import Gravity.SpinBasis

noncomputable section
@[expose] public section
namespace Gravity.TorusScreen
open SpinRows SpinChart Filter Set
open scoped Topology ComplexInnerProductSpace ComplexConjugate ContDiff


open TorusModes Module
open scoped RealInnerProductSpace

abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Vector := Fin 3 → ℝ
abbrev Wave := Fin 3 → ℤ
def vector (k : Wave) : Vector := fun i => k i
def axis (k : Wave) : Space := WithLp.toLp 2 (vector k)
def plane (k : Wave) := (ℝ ∙ axis k)ᗮ

theorem negative (k : Wave) : plane (-k) = plane k := by
  have e : axis (-k) = -axis k := PiLp.ext fun i => by simp [axis,vector]
  have s (x : Space) : (ℝ ∙ -x) ≤ (ℝ ∙ x) :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      (Submodule.neg_mem _ (Submodule.mem_span_singleton_self x)))
  rw [plane,e,show (ℝ ∙ -axis k) = (ℝ ∙ axis k) from
    le_antisymm (s _) (by simpa using s (-axis k)),plane]

theorem rank (k : Wave) : 2 ≤ finrank ℝ (plane k) := by
  have e := (ℝ ∙ axis k).finrank_add_finrank_orthogonal
  rw [show finrank ℝ Space = 3 by simp [Space,finrank_euclideanSpace]] at e
  rw [plane]
  by_cases h : axis k = 0
  · rw [h,Submodule.span_zero_singleton,finrank_bot] at e
    rw [h,Submodule.span_zero_singleton]
    omega
  rw [finrank_span_singleton h] at e
  omega

def choose (S : Submodule ℝ Space) (h : 2 ≤ finrank ℝ S) (b : Bool) : S :=
  stdOrthonormalBasis ℝ S ⟨if b then 1 else 0,by split <;> omega⟩
def basis (k : Wave) (b : Bool) : Vector := fun i => (choose (plane k) (rank k) b : Space) i

theorem opposite (k : Wave) (b : Bool) : basis (-k) b = basis k b := by
  have e (P Q : Submodule ℝ Space) (p : 2 ≤ finrank ℝ P) (q : 2 ≤ finrank ℝ Q) (a : P = Q) :
      (choose P p b : Space) = (choose Q q b : Space) := by subst Q;rfl
  exact congrArg (fun v : Space => v.ofLp) (e _ _ (rank _) (rank _) (negative k))

theorem product (x y : Space) : inner ℝ x y = x.ofLp ⬝ᵥ y.ofLp := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct,mul_comm]

theorem normal (k : Wave) (b : Bool) : basis k b ⬝ᵥ vector k = 0 := by
  have h := Submodule.mem_orthogonal_singleton_iff_inner_left.mp (choose (plane k) (rank k) b).property
  rw [product] at h
  exact h

theorem orth (k : Wave) (b c : Bool) :
    basis k b ⬝ᵥ basis k c = if b = c then 1 else 0 := by
  change (choose (plane k) (rank k) b : Space).ofLp ⬝ᵥ
    (choose (plane k) (rank k) c : Space).ofLp = _
  rw [← product]
  change inner ℝ (choose (plane k) (rank k) b) (choose (plane k) (rank k) c) = _
  rw [choose,choose,OrthonormalBasis.inner_eq_ite]
  cases b <;> cases c <;> simp [Fin.ext_iff]

end Gravity.TorusScreen
