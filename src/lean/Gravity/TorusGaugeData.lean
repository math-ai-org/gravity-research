module
public import Gravity.TorusSpatialConstraint

/-! The undetermined derivatives of the time row add a pure
time-time component to the lowered connection. The harmonic
condition therefore fixes them by one scalar pivot per component. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusGaugeData
open TorusConnection TorusCoordinates TorusPivot
open HarmonicJets (Index Vec)
open scoped Matrix

def clock (S : Mat) (A : Tensor) : Vec := fun i => ∑ j, (lower A j * S) i j

def row (v : Vec) : Mat := Matrix.of fun i j =>
  (if i = 0 then v j else 0) + (if j = 0 then v i else 0)
def adjust (v : Vec) (i : Index) : Mat := if i = 0 then row v else 0

def solve (S : Mat) (A : Tensor) : Vec := fun i => -clock S A i / S 0 0
def complete (S : Mat) (A : Tensor) := A + adjust (solve S A)

variable {G S : Mat} {A : Tensor}

theorem identify (u : IsUnit G.det) (A : Tensor) :
    G *ᵥ contracted G⁻¹ (gamma G A) = clock G⁻¹ A := by
  funext i
  simp only [Matrix.mulVec,dotProduct,contracted,Finset.mul_sum]
  rw [Finset.sum_comm,clock]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (G * (gamma G A j * G⁻¹)) i j = _
  rw [gamma,← mul_assoc,← mul_assoc,Matrix.mul_nonsing_inv _ u,one_mul]

theorem symmetric (v : Vec) : Sym (adjust v) := by
  intro i j k
  by_cases h : i = 0
  · simp only [adjust,h,ite_true,row,Matrix.of_apply,add_comm]
  · simp [adjust,h]

theorem lowerAdjust (A : Tensor) (v : Vec) (i j k : Index) :
    lower (A + adjust v) i j k =
      lower A i j k + if i = 0 ∧ k = 0 then v j else 0 := by
  by_cases e : i = 0 <;> by_cases f : j = 0 <;> by_cases g : k = 0 <;>
    simp [lower,adjust,row,e,f,g] <;> ring

theorem change (S : Mat) (A : Tensor) (v : Vec) (i : Index) :
    clock S (A + adjust v) i = clock S A i + S 0 0 * v i := by
  simp only [clock,Matrix.mul_apply,lowerAdjust,add_mul,Finset.sum_add_distrib]
  simp [ite_and,mul_comm]

theorem unique (u : S 0 0 ≠ 0) (A : Tensor) (v : Vec) :
    clock S (A + adjust v) = 0 ↔ v = solve S A := by
  constructor
  · intro e
    funext i
    have f := congrFun e i
    rw [change,Pi.zero_apply] at f
    rw [solve,eq_div_iff u]
    linarith
  · rintro rfl
    funext i
    rw [change,solve,mul_div_cancel₀ _ u,add_neg_cancel]
    rfl

theorem harmonic (u : S 0 0 ≠ 0) (A : Tensor) : clock S (complete S A) = 0 :=
  (unique u A _).mpr rfl

theorem fixed (S : Mat) (A : Tensor) (i j : Fin 3) :
    complete S A 0 i.succ j.succ = A 0 i.succ j.succ := by
  simp [complete,adjust,row]

theorem spatial (S : Mat) (A : Tensor) (i : Fin 3) : complete S A i.succ = A i.succ := by
  simp [complete,adjust]

theorem compatible (S : Mat) (a : Sym A) : Sym (complete S A) := by
  intro i j k
  simp only [complete,Pi.add_apply,Matrix.add_apply,a i j k,symmetric (solve S A) i j k]

end Gravity.TorusGaugeData
