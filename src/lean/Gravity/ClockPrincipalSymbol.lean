module
public import Gravity.ClockPrincipalExchange

/-! Differential coefficients are obtained by varying each of the
seven configuration entries before integrations by parts. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff
open Jet (smooth adjoint partialGrad partialHess evaluate)
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {b : Patch → B} {v : Patch → X} {P : B → ℝ} {J : Prolongation B}
  {N M : Patch → ℝ}

def component (v : Patch → X) (a : Fin 7) (x : Patch) := v x a

def alongAxis (a : Fin 7) (η : Patch → ℝ) (x : Patch) := η x • axis a

structure Symbol where
  Q : Fin 7 → I → I → Patch → ℝ
  L : Fin 7 → I → Patch → ℝ
  q : ∀ a i j, smooth (Q a i j)
  l : ∀ a i, smooth (L a i)
  sym : ∀ a i j, Q a i j = Q a j i

namespace Symbol
variable (A : Symbol)

/-- Zeroth order terms may depend on the entire background. -/
def represents (J : Prolongation B) (P : B → ℝ) (b : Patch → B) :=
  ∀ a x, ∃ Z, ∀ η, smooth η →
    fderiv ℝ P (b x) (J.op (alongAxis a η) x) =
      Z * η x + applied (A.L a) (A.Q a) η x

theorem splitAxis (N : Patch → ℝ) (v : Patch → X) :
    N • v = ∑ a, alongAxis a (N * component v a) := by
  funext x i
  simp [alongAxis,component,axis,Pi.smul_apply',Finset.sum_apply,Pi.single_apply]

theorem action (h : A.represents J P b) (n : smooth N) (m : smooth M) (d : ContDiff ℝ ∞ v)
    (x : Patch) : fderiv ℝ P (b x) (J.exchange N M v x) =
      ∑ a, tested (A.L a) (A.Q a) N M (component v a) x := by
  simp only [Prolongation.exchange,splitAxis N v,splitAxis M v,map_sum,
    Pi.sub_apply,Pi.smul_apply',Finset.sum_apply,map_sub,map_smul,smul_eq_mul,
    Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  obtain ⟨Z,e⟩ := h a x
  have r : smooth (component v a) := contDiff_pi.mp d a
  rw [e (N * component v a) (n.mul r),e (M * component v a) (m.mul r)]
  simp only [tested,Pi.mul_apply]
  ring

def response (v : Patch → X) (N M : Patch → ℝ) (x : Patch) :=
  ∑ a, transport (A.L a) (A.Q a) (Y N M) x * component v a x

theorem integratedAction (h : A.represents J P b)
    (n : test univ N) (m : test univ M) (d : ContDiff ℝ ∞ v) :
    Integrable (fun x => fderiv ℝ P (b x) (J.exchange N M v x)) ∧
    (∫ x, fderiv ℝ P (b x) (J.exchange N M v x)) = ∫ x, A.response v N M x := by
  have e (a : Fin 7) := transposePair (A.l a) (A.q a) (A.sym a) n m
    (show smooth (component v a) from contDiff_pi.mp d a)
  simp_rw [A.action h n.1 m.1 d]
  refine ⟨integrable_finsetSum _ fun a _ => (e a).1,?_⟩
  unfold response
  rw [integral_finsetSum _ (fun a _ => (e a).1),integral_finsetSum _ (fun a _ => (e a).2.1)]
  exact Finset.sum_congr rfl fun a _ => (e a).2.2

end Symbol
end Gravity.ClockRecursion
