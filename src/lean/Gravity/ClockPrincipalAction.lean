module
public import Gravity.ClockPrincipalQuadratic

/-! The degree-two equation follows from the tested configuration
identity with the actual coefficient of the Legendre transform. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff
open Jet (smooth adjoint partialGrad partialHess evaluate)
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {b : Patch → B} {v : Patch → X} {P : B → ℝ} {J : Prolongation B}
  {N M : Patch → ℝ}
variable [FiniteDimensional ℝ B] {H : B → X → ℝ} {z : B}

theorem fullTest {O : Set Patch} (n : test O N) : test univ N :=
  ⟨n.1,n.2.1,fun x h => (h (mem_univ x)).elim⟩

namespace SectionData
variable (q : SectionData B) {A : Symbol}

theorem quadraticAction (law : q.reads H) (bg : ∀ x, ∀ᶠ y in 𝓝 (q.b x), Regular H y ∧ H y 0 = -P y)
    (dp : ∀ x, DifferentiableAt ℝ P (q.b x)) (a : A.represents q.J P q.b)
    (n : test q.O N) (m : test q.O M) (d : ContDiff ℝ ∞ v) (c : HasCompactSupport v) :
    testShift (quadratic H) q.b v (q.g.shift N M) = ∫ x, A.response v N M x := by
  obtain ⟨W,h,r⟩ := law
  have s := q.g.smoothShift n.1 m.1
  have cs := q.g.compactShift n.2.1 M
  obtain ⟨ρ,p,k,e⟩ := coverExists n.2.1 m.2.1 cs
  have z := q.J.closing h q.smooth (r N M n m) e d c
  have t := integratedLaw p k (F := scaled H) (base := fun y => (q.b y,v y))
    (fun y _ => smoothScaled (h.regular y) _) (q.smooth.prodMk d)
    ((q.J.regularExchange n.1 m.1 d).prodMk contDiff_const) (contDiff_const.prodMk s) z 2
  obtain ⟨i,u⟩ := A.integratedAction a (fullTest n) (fullTest m) d
  have j := shiftIntegrable q.smooth d s cs (fun x => regularQuadratic (h.regular x) _)
  rw [← u]
  apply Eq.symm
  apply sub_eq_zero.mp
  apply (mul_eq_zero_iff_left (by norm_num : (2:ℝ) ≠ 0)).mp
  unfold testShift
  rw [← integral_sub i j,← integral_const_mul]
  refine Eq.trans ?_ t
  apply integral_congr_ae
  filter_upwards with y
  rw [show (2:ℕ)-2 = 0 from rfl,restRate (bg y) (dp y),← quadraticRate (h.regular y)]
  norm_num
  by_cases hy : ρ y = 1
  · rw [hy]; ring
  obtain ⟨l,o,w⟩ := e y hy
  have eq : q.J.exchange N M v y = 0 := by simp [Prolongation.exchange,Pi.smul_apply',l,o]
  rw [eq,w,show ((0,0) : B × X) = 0 from rfl,map_zero,map_zero]
  ring

end SectionData
end Gravity.ClockRecursion
