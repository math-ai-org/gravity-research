module
public import Gravity.TorusSpinColumns
public import Gravity.SpinBasis

noncomputable section
@[expose] public section
namespace Gravity.TorusSpinRow
open SpinRows SpinChart Filter Set
open scoped Topology ComplexInnerProductSpace ComplexConjugate ContDiff

open TorusModes TorusCalibration TorusSpinModes SpinMatch SpinRecord TorusSamples
variable {m : ℕ}

abbrev Active (m : ℕ) := {j : low m // selected m j}
abbrev Label (m : ℕ) := Option (Bool × Active m)
abbrev Space (m : ℕ) := Many (Group m) 3

def sector (j : Active m) : Fin 3 :=
  ⟨j.val.val.2.val - 8,by have := j.property.2;omega⟩

theorem same {j k : Active m} (a : sector j = sector k) :
    j.val.val.1 = k.val.val.1 ↔ j = k := by
  refine ⟨fun h => Subtype.ext (Subtype.ext (Prod.ext h (Fin.ext ?_))),by rintro rfl; rfl⟩
  have x := j.property.2
  have y := k.property.2
  have e := congrArg Fin.val a
  simp only [sector] at e
  omega

def vec (b : Bool) (j : Active m) := if b then two j.val else one j.val

def base (m : ℕ) := power (ref (steps m)) 3

def row (j : Active m) (u : Row (Group m)) : Space m :=
  tensor fun i : Fin 3 => if i = sector j then u else ref (steps m)

def frame (m : ℕ) : Label m → Space m
  | none => base m
  | some (b,j) => row j (vec b j)

theorem orth (b : Bool) (j : Active m) :
    ⟪ref (steps m),vec b j⟫ = 0 := by cases b;exact refOne _;exact refTwo _

theorem rowRef (b : Bool) (j : Active m) :
    ⟪base m,row j (vec b j)⟫ = 0 := by
  rw [base,power,row,SpinRows.factor]
  refine Finset.prod_eq_zero (Finset.mem_univ (sector j)) ?_
  rw [ite_eq_left rfl,orth]

theorem separate (b c : Bool) (j k : Active m) (h : sector j ≠ sector k) :
    ⟪row j (vec b j),row k (vec c k)⟫ = 0 := by
  rw [row,row,SpinRows.factor]
  refine Finset.prod_eq_zero (Finset.mem_univ (sector k)) ?_
  rw [ite_eq_right (Ne.symm h),ite_eq_left rfl,orth]

theorem together (b c : Bool) (j k : Active m) (h : sector j = sector k) :
    ⟪row j (vec b j),row k (vec c k)⟫ = ⟪vec b j,vec c k⟫ := by
  rw [row,row,SpinRows.factor,h,Finset.prod_eq_single (sector k)]
  · simp
  · intro i _ a
    rw [ite_eq_right a,ite_eq_right a,SpinRecord.reference]
  simp

theorem pair (b c : Bool) (j k : Active m) :
    ⟪row j (vec b j),row k (vec c k)⟫ =
      if (b,j) = (c,k) then 1 else 0 := by
  by_cases h : sector j = sector k
  · rw [together b c j k h]
    cases b <;> cases c
    · rw [vec,vec,ite_eq_right (by decide),ite_eq_right (by decide),TorusSpinModes.first]
      simp [same h]
    · simp [vec,TorusSpinModes.cross _ _ k.property.1]
    · rw [← inner_conj_symm]
      simp [vec,TorusSpinModes.cross _ _ j.property.1]
    simp [vec,TorusSpinModes.second _ _ j.property.1 k.property.1,same h]
  have e : j ≠ k := fun a => h (congrArg sector a)
  simp [separate b c j k h,e]

theorem orthonormal (m : ℕ) : Orthonormal ℂ (frame m) := by
  classical
  rw [orthonormal_iff_ite]
  rintro (_|⟨b,j⟩) (_|⟨c,k⟩)
  · simp only [frame,base,power,SpinRows.factor,SpinRecord.reference,Finset.prod_const_one,ite_true]
  · simp [frame,rowRef]
  · rw [← inner_conj_symm]; simp [frame,rowRef]
  simp only [frame,pair,Option.some.injEq]

end Gravity.TorusSpinRow
