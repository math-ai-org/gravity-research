module
public import Gravity.SpinAtlas
public import Gravity.SpinLogical

noncomputable section
@[expose] public section
namespace Gravity.SpinBasis
open SpinRows SpinChart Filter Set
open scoped Topology ComplexInnerProductSpace ComplexConjugate ContDiff

open Module

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] {ι : Type}

omit [FiniteDimensional ℂ E] in
theorem onSpan {v : ι → E} (h : Orthonormal ℂ v) :
    Orthonormal ℂ (Basis.span h.linearIndependent) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  rw [Basis.span_apply,Basis.span_apply]
  exact orthonormal_iff_ite.mp h i j

theorem rotate {u v : ι → E} (a : Orthonormal ℂ u) (b : Orthonormal ℂ v) :
    ∃ U : E ≃ₗᵢ[ℂ] E, ∀ i, U (u i) = v i := by
  let B := (onSpan a).equiv (onSpan b) (Equiv.refl _)
  let L := (Submodule.span ℂ (range v)).subtypeₗᵢ.comp B.toLinearIsometry
  refine ⟨L.extend.toLinearIsometryEquiv rfl,fun i => ?_⟩
  let w := Basis.span a.linearIndependent i
  have t : (w : E) = u i := congrArg Subtype.val (Basis.span_apply _ _)
  change L.extend (u i) = _
  rw [← t,LinearIsometry.extend_apply]
  change (B w : E) = v i
  have k : B w = Basis.span b.linearIndependent i :=
    (onSpan a).equiv_apply (onSpan b) (Equiv.refl _) i
  rw [k,Basis.span_apply]

theorem map {u : ι → E} {τ : Type} [Fintype τ]
    (eq : finrank ℂ E = Fintype.card τ) (a : Orthonormal ℂ u) (i : ι ↪ τ) :
    ∃ U : Row τ ≃ₗᵢ[ℂ] E, ∀ j, U (EuclideanSpace.basisFun τ ℂ (i j)) = u j := by
  let D : Row τ ≃ₗᵢ[ℂ] E := SpinLogical.matchRank (by rw [finrank_euclideanSpace,eq])
  let v := (EuclideanSpace.basisFun τ ℂ) ∘ i
  have h : Orthonormal ℂ v := (EuclideanSpace.basisFun τ ℂ).orthonormal.comp i i.injective
  have b : Orthonormal ℂ (D ∘ v) := by
    classical
    exact orthonormal_iff_ite.mpr fun j k => (D.inner_map_map (v j) (v k)).trans
      (orthonormal_iff_ite.mp h j k)
  obtain ⟨U,e⟩ := rotate b a
  exact ⟨D.trans U,e⟩

end Gravity.SpinBasis
