module
public import Gravity.GraphDirections

noncomputable section
@[expose] public section
namespace Gravity.TorusSpatialOpen
open GraphDirections Matrix Filter Set
open scoped Matrix.Norms.Operator
open scoped Topology ComplexInnerProductSpace ComplexConjugate ContDiff


theorem stable {M : Space} (h : M.PosDef) :
    ∀ᶠ Y in 𝓝 M, Y.IsSymm → Y.PosDef := by
  let F := fun p : Space × V => p.2 ⬝ᵥ p.1 *ᵥ p.2
  have c : Continuous F := by
    simp only [F,dotProduct,mulVec]
    fun_prop
  have s : ({M} : Set Space) ×ˢ Metric.sphere (0:V) 1 ⊆ {p | 0 < F p} := by
    rintro ⟨Y,x⟩ ⟨rfl : Y = M,hx⟩
    have a : x ≠ 0 := by intro e;simp [e] at hx
    simpa [F] using h.dotProduct_mulVec_pos a
  obtain ⟨u,v,o,_,i,j,k⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere _ _) (isOpen_lt continuous_const c) s
  filter_upwards [o.mem_nhds (i rfl)] with Y y
  intro sym
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr sym) ?_
  intro x a
  let r := ‖x‖⁻¹
  have b : 0 < r := inv_pos.mpr (norm_pos_iff.mpr a)
  have z : r • x ∈ Metric.sphere (0:V) 1 := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg b.le,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr a)]
  have w : 0 < F (Y,r • x) := k ⟨y,j z⟩
  simp only [F,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul] at w
  rw [star_trivial]
  exact pos_of_mul_pos_right (pos_of_mul_pos_right w b.le) b.le

end Gravity.TorusSpatialOpen
