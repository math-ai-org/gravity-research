module
public import Gravity.SpinSwap

noncomputable section
@[expose] public section
namespace Gravity.SpinCompact
open SpinRows SpinChart Filter Set
open scoped Topology ComplexInnerProductSpace ComplexConjugate ContDiff

variable {σ : Type} [Fintype σ]

/-! Extend a linear symplectic embedding by conjugating a local
exchange on two orthogonal copies of the row space. -/
open SpinMotion SpinMixer SpinSwap

def lift (A : Linear σ) : Linear (Bool × σ) where
  run := pack.comp ((A.run.comp (side false)).prod (side true))
  back := pack.comp ((A.back.comp (side false)).prod (side true))
  left z := by
    change pack (A.back (A.run (side false z)),side true z) = _
    rw [A.left _,split]
  right z := by
    change pack (A.run (A.back (side false z)),side true z) = _
    rw [A.right _,split]
  form u v := by
    change omega (pack (A.run (side false u),side true u))
      (pack (A.run (side false v),side true v)) = _
    rw [add,A.form,← SpinMixer.add,split,split]

def incl : Row σ →L[ℝ] Doubled σ :=
  pack.comp ((ContinuousLinearMap.id ℝ (Row σ)).prod 0)

def Maps (A : Linear σ) (j : σ) :=
  (∀ x, x j = 0 → A.run x j = 0) ∧ (∀ x, x j = 0 → A.back x j = 0)

theorem plane {A : Linear σ} {j : σ} (a : Maps A j) {x : Doubled σ} (h : Plane j x) :
    Plane j ((lift A).run x) ∧ Plane j ((lift A).back x) := by
  constructor
  · intro b
    cases b
    · exact a.1 (side false x) (h false)
    exact h true
  intro b
  cases b
  · exact a.2 (side false x) (h false)
  exact h true

theorem extension (A : Linear σ) (j : σ) (a : Maps A j) {r : ℝ} (p : 0 < r) :
    ∃ M : Motion (Bool × σ), Supported M r ∧ (∀ x, Plane j x → Plane j (M.run x)) ∧
      ∀ᶠ z : Row σ in 𝓝 0, M.run (incl z) = incl (A.run z) := by
  obtain ⟨d,q,h,s⟩ := shrink (lift A) p
  obtain ⟨S,u,v,b⟩ := localSwap σ q
  refine ⟨((lift A).conjugate S).comp S,product (s S u) u h,fun x hx => ?_,?_⟩
  · exact (plane a (b _ _ (plane a (b _ _ hx)).2)).1
  have e : Tendsto (incl (σ := σ)) (𝓝 0) (𝓝 0) :=
    by simpa using! (incl (σ := σ)).continuous.tendsto (0:Row σ)
  let other := pack.comp ((0 : Row σ →L[ℝ] Row σ).prod (ContinuousLinearMap.id ℝ (Row σ)))
  have f : Tendsto other (𝓝 0) (𝓝 0) := by simpa using! other.continuous.tendsto 0
  filter_upwards [e.eventually v,f.eventually v] with z hz hy
  have l : (lift A).back (reverse (incl z)) = other z := by
    change pack (A.back 0,z) = pack (0,z)
    rw [map_zero]
  change (lift A).run (S.run ((lift A).back (S.run (incl z)))) = _
  rw [hz,l,hy]
  rfl

theorem calibrated (A : Linear σ) (j : σ) (a : Maps A j) :
    ∃ M : Motion (Bool × σ), Supported M (3/4) ∧
      (∀ x, Plane j x → Plane j (M.run x)) ∧
      ∀ᶠ z : Row σ in 𝓝 0, M.run (incl z) = incl (A.run z) :=
  extension A j a (by norm_num)

end Gravity.SpinCompact
