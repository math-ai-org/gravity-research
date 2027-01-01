module
public import Gravity.ClockShellCriterion

/-! Both energy-sign examples give analytic solutions with a moving scalar.
Weak closure holds on every constrained chart of each example. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockKinetic
open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Plane

def signData (t : ℝ) : Data where
  w := ![1,0,0]
  a := fun _ => 0
  φ := id
  Y := flat t
  aa := analyticAt_const
  aφ := analyticAt_id
  aY := by
    have h : flat t = fun x : ℝ => x • (![1/2,1/2,0,0,0,0,0] : X) + flat t 0 := by
      funext x i
      fin_cases i <;> simp [flat] <;> ring
    rw [h]
    exact (analyticAt_id.fun_smul analyticAt_const).fun_add analyticAt_const
  a0 := rfl
  da := by simp

variable {A t : ℝ}
def signs (A t : ℝ) := (A = 1 ∧ t = 0) ∨ (A = -1 ∧ t = 1 / Real.sqrt 2)

theorem satisfies (h : signs A t) (x : ℝ) :
    constraints (kinetic A 1) (-1) (A/2) 0 0 (signData t).w (signData t).a
      (signData t).φ (signData t).Y x := by
  have d : HasDerivAt (flat t) (![1/2,1/2,0,0,0,0,0] : X) x := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i <;> simp [flat] <;>
      first | exact hasDerivAt_const _ _ | simpa using (hasDerivAt_id' x).div_const 2
  constructor
  · have a := (energySigns x A t h).2.1
    norm_num [physical,potential,norm2,signData,Fin.sum_univ_three]
    linarith
  intro i
  fin_cases i <;> norm_num [signData,contract,d.deriv,Fin.sum_univ_three,slot,flat]

theorem live (h : signs A t) :
    ∃ q : Chart, q.solution univ (kinetic A 1) (-1) (A/2) 0 0 ∧
      V (kinetic A 1) q.center ≠ 0 ∧ ∃ i, q.slope i ≠ 0 := by
  obtain ⟨U,o,z,a⟩ := (signData t).lift isOpen_univ (mem_univ _) (Eventually.of_forall (satisfies h))
  refine ⟨_,a,?_,0,?_⟩
  · norm_num [V,(kineticDiff A 1 _).2,Chart.center,Data.chart,physical,signData,flat,axis,
      Pi.single_apply,trP]
  simp [Chart.slope,Data.chart,signData]

theorem allSolutions (A : ℝ) : weakClosure univ (kinetic A 1) (-1) (A/2) 0 0 := by
  intro q sol v _ N M n m
  exact Chart.weak isOpen_univ (A := A) (Z := 1) (by ring)
    (fun x _ => by simp [kinetic,trP]) sol v n m

end Plane
end Gravity.ClockKinetic
