module
public import Gravity.ClockJoint
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! A positive quadrature for any finite list of continuous moments.
The nodes depend on the cutoff and are selected before the spin state.
The same nodes integrate every linear combination of the moments. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockQuadratureTime
open Set Filter Topology MeasureTheory

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def weights (n : ℕ) : Set (Fin n → ℝ) := {w | 0 ≤ w} ∩ {w | ∑ i, w i = 1}

theorem compactWeights (n : ℕ) : IsCompact (weights n) := by
  refine (isCompact_Icc (a := (0 : Fin n → ℝ)) (b := 1)).of_isClosed_subset
    (isClosed_Ici.inter (isClosed_eq (by fun_prop) continuous_const)) ?_
  rintro w ⟨pos,total⟩
  exact ⟨pos,fun i => (Finset.single_le_sum (f := w) (fun j _ => pos j)
    (Finset.mem_univ i)).trans_eq total⟩

theorem compactHull {s : Set E} (hs : IsCompact s) : IsCompact (convexHull ℝ s) := by
  let T (n : ℕ) : Set ((Fin n → ℝ) × (Fin n → E)) :=
    weights n ×ˢ {z | ∀ i, z i ∈ s}
  let g (n : ℕ) (p : (Fin n → ℝ) × (Fin n → E)) := ∑ i, p.1 i • p.2 i
  have h (n : ℕ) : IsCompact (g n '' T n) :=
    ((compactWeights n).prod
      (isCompact_pi_infinite (s := fun _ : Fin n => s) fun _ => hs)).image
        (by unfold g; fun_prop)
  have eq : convexHull ℝ s =
      ⋃ n : Fin (Module.finrank ℝ E + 2), g n '' T n := by
    ext x
    rw [Set.mem_iUnion]
    constructor
    · intro hx
      obtain ⟨ι,hi,z,w,sub,ind,pos,total,eq⟩ := eq_pos_convex_span_of_mem_convexHull hx
      have d := ind.card_le_finrank_succ.trans (Nat.add_le_add_right
        (Submodule.finrank_le (vectorSpan ℝ (Set.range z))) 1)
      let e := (Fintype.equivFin ι).symm
      refine ⟨⟨Fintype.card ι,by omega⟩,(w ∘ e,z ∘ e),⟨⟨fun i => (pos _).le,?_⟩,
        fun i => sub (mem_range_self _)⟩,?_⟩
      · exact (Equiv.sum_comp e w).trans total
      · exact (Equiv.sum_comp e (fun i => w i • z i)).trans eq
    rintro ⟨n,⟨w,z⟩,⟨⟨hw,sum⟩,sub⟩,rfl⟩
    exact mem_convexHull_iff_exists_fintype.mpr ⟨Fin n,inferInstance,w,z,hw,sum,sub,rfl⟩
  rw [eq]
  exact isCompact_iUnion fun i => h i

/-- Use an atom for a zero-length slab. -/
def measure (a b : ℝ) : Measure ℝ :=
  if a = b then Measure.dirac a else volume.restrict (Ioc a b)

instance finite (a b : ℝ) : IsFiniteMeasure (measure a b) := by
  unfold measure
  split <;> infer_instance

theorem support {a b : ℝ} (hab : a ≤ b) : ∀ᵐ t ∂measure a b, t ∈ Icc a b := by
  unfold measure
  split
  · subst b; simp
  exact (ae_restrict_mem measurableSet_Ioc).mono fun _ h => Ioc_subset_Icc_self h

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem integrable {a b : ℝ} {f : ℝ → E} (c : ContinuousOn f (Icc a b)) :
    Integrable f (measure a b) := by
  unfold measure
  split
  · exact integrable_dirac (eNorm_lt_top)
  exact (c.integrableOn_Icc).mono_set Ioc_subset_Icc_self

theorem quadrature {a b : ℝ} (hab : a ≤ b) {f : ℝ → E} (c : ContinuousOn f (Icc a b)) :
    ∃ (m : ℕ) (t w : Fin m → ℝ), (∀ i, t i ∈ Icc a b) ∧ (∀ i, 0 ≤ w i) ∧
      ∑ i, w i = (measure a b).real Set.univ ∧
      (∫ x, f x ∂measure a b) = ∑ i, w i • f (t i) := by
  let μ := measure a b
  have nz : μ Set.univ ≠ 0 := by
    unfold μ measure
    split
    · simp
    next h =>
      simp [Real.volume_Ioc, lt_of_le_of_ne hab h]
  have : NeZero μ := ⟨fun e => nz (by rw [e]; rfl)⟩
  have pos : μ.real Set.univ ≠ 0 := (ENNReal.toReal_pos nz (measure_ne_top _ _)).ne'
  let S := f '' Icc a b
  have avg : (⨍ x, f x ∂μ) ∈ convexHull ℝ S :=
    (convex_convexHull ℝ S).average_mem (compactHull (isCompact_Icc.image_of_continuousOn c)).isClosed
      ((support hab).mono fun x hx => subset_convexHull ℝ S (mem_image_of_mem f hx)) (integrable c)
  obtain ⟨ι,hi,w,z,hw,sum,sub,e⟩ := mem_convexHull_iff_exists_fintype.mp avg
  choose t ht he using sub
  let r := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι,t ∘ r,fun i => μ.real Set.univ * w (r i),fun _ => ht _,
    fun _ => mul_nonneg measureReal_nonneg (hw _),?_,?_⟩
  · rw [← Finset.mul_sum,Equiv.sum_comp r w,sum,mul_one]
  simp only [Function.comp_apply,he,mul_smul,← Finset.smul_sum]
  rw [Equiv.sum_comp r (fun i => w i • z i),e, average_eq,smul_inv_smul₀ pos]

end Gravity.ClockQuadratureTime
