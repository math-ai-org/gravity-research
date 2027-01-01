module
public import Gravity.ClockSpacetimeContraction

/-! The clock readings and the Hamilton equations imply the
Einstein–scalar system, with the cosmological term on the left.
The output curvature and stress are computed from the configuration
alone. There is one coupling and one constant for the entire domain. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion.Space
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff Matrix Matrix.Norms.Operator
open Potential
open Jet (smooth Triple Quad)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {π : E →L[ℝ] Site} {J : Prolongation E} {F : Potential.Normal.Polynomial}
  {H : E → X → ℝ} {Ω : Set E} {W : Set (E × X)}
  {O : Set Patch} {t : ℝ} {x : Patch}

namespace History
variable {Z : History E} (a : Z.Solution π J H W O t) (hx : x ∈ O)

open Gravity.ClockRecursion.Potential.Normal (Γ)
variable (r : ∀ᶠ u in 𝓝 t, Z.Solution π J H W O u)
variable (m : Model π F H Ω W)
namespace Solution
include hx r

include m
theorem scalarCurvature :
    Z.contract π (Z.ric π) (t,x) = (Z.observer π H t x).scalarR := by
  simp only [contract,Fintype.sum_option,literal hx r m,inverseEq Z π H,Observer.inv4,
    Observer.ricci4,Observer.scalarR,tr,zero_mul,Finset.sum_const_zero,zero_add,add_zero,
    neg_one_mul]
  rw [add_comm,← sub_eq_add_neg]
  rfl

omit r m in
include a in
theorem norm :
    Z.contract π (Z.source π) (t,x) = (Z.observer π H t x).gradientNorm := by
  simp only [contract,source,inverseEq Z π H,a.gradient hx,Observer.gradientNorm,mul_assoc]

theorem pointwise [FiniteDimensional ℝ E] :
    Z.EinsteinScalar π (1 / (2*m.B)) (m.U / (2*m.B)) (t,x) := by
  have v := r.self_of_nhds
  obtain ⟨w,l⟩ := v.field hx m
  refine ⟨(box hx r m).trans w,fun i j => ?_⟩
  have e := l i j
  simp only [reversed,literal hx r m,scalarCurvature hx r m,source,
    metricEq Z π H,v.gradient hx,v.norm hx]
  have b := m.positive
  unfold Observer.equations Observer.einstein Observer.matter at e
  field_simp
  linarith

end Solution
end History

theorem gravity [FiniteDimensional ℝ E] (m : Model π F H Ω W) :
    ∃ g : ℝ, 0 < g ∧ m.B = 1 / (2 * g^2) ∧
      ∀ (Z : History E) (J : Prolongation E) (O : Set Patch) (T : Set ℝ),
        IsOpen T → (∀ t ∈ T, Z.Solution π J H W O t) →
        ∀ t ∈ T, ∀ x ∈ O, Z.EinsteinScalar π (g^2) (m.U / (2*m.B)) (t,x) := by
  have b := m.positive
  refine ⟨Real.sqrt (1/(2*m.B)),by positivity,?_,?_⟩
  · rw [Real.sq_sqrt (by positivity)]
    field_simp
  intro Z J O T o sol t ht x hx
  rw [Real.sq_sqrt (by positivity)]
  exact History.Solution.pointwise hx ((o.eventually_mem ht).mono sol) m

end Gravity.ClockRecursion.Space
