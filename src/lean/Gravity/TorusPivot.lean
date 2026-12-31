module
public import Gravity.TorusCoordinates

/-! One step of indefinite Gram–Schmidt, in row coordinates. The
pivot has the prescribed sign. Completed rows remain unchanged. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusPivot
open TorusCoordinates HarmonicJets
open scoped Matrix

def Valid (G : Mat) (i : Index) := 0 < sign i * G i i
def Row (G : Mat) (a : Index) := ∀ b, G a b = η a b
def Symmetric (G : Mat) := ∀ a b, G a b = G b a

def factor (G : Mat) (i a : Index) :=
  if a = i then (Real.sqrt (sign i * G i i))⁻¹ - 1 else -(G a i / G i i)

def step (G : Mat) (i : Index) : Mat :=
  1 + Matrix.of (fun a b => if i = b then factor G i a else 0)

def next (G : Mat) (i : Index) := step G i * G * (step G i)ᵀ

variable {G : Mat} {i a : Index}

theorem left (G A : Mat) (i a b : Index) :
    (step G i * A) a b = A a b + factor G i a * A i b := by
  rw [step,add_mul,one_mul]
  simp [Matrix.mul_apply]

theorem right (G A : Mat) (i a b : Index) :
    (A * (step G i)ᵀ) a b = A a b + factor G i b * A a i := by
  change ((A * (step G i)ᵀ)ᵀ) b a = _
  rw [Matrix.transpose_mul,Matrix.transpose_transpose,left]
  rfl

theorem symmetric (s : Symmetric G) (i : Index) : Symmetric (next G i) := by
  have t : Gᵀ = G := Matrix.ext fun a b => s b a
  have eq : (next G i)ᵀ = next G i := by
    rw [next,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_mul,t,mul_assoc]
  exact fun a b => congrArg (fun m : Mat => m b a) eq

theorem nz (p : Valid G i) : G i i ≠ 0 :=
  right_ne_zero_of_mul (ne_of_gt p)

theorem normalize (p : Valid G i) (s : Symmetric G) : Row (next G i) i := by
  intro b
  rw [next,right,left,left]
  by_cases e : b = i
  · subst b
    have y : (Real.sqrt (sign i * G i i)) ^ 2 = sign i * G i i := Real.sq_sqrt (le_of_lt p)
    have r : 1 + factor G i i = (Real.sqrt (sign i * G i i))⁻¹ := by simp [factor]
    calc
      _ = (1 + factor G i i)^2 * G i i := by ring
      _ = sign i := by
        rw [r,inv_pow,y,mul_comm,← div_eq_mul_inv,div_eq_iff (ne_of_gt p),← mul_assoc,signature,one_mul]
      _ = η i i := by simp [η]
  · simp only [factor,ite_true,ite_eq_right e,η,ite_eq_right (Ne.symm e),s b i]
    have n := nz p
    field_simp
    ring

theorem preserve (h : Row G a) (n : a ≠ i) : Row (next G i) a := by
  have z : G a i = 0 := by rw [h]; simp [η,n]
  have f : factor G i a = 0 := by simp [factor,n,z]
  intro b
  rw [next,right,left,left,f,z,zero_mul,zero_mul,add_zero,add_zero,mul_zero,add_zero,h]

theorem timeColumn {E : Mat} (h : ∀ a, E a 0 = if a = 0 then 1 else 0)
    (n : i ≠ 0) (G : Mat) : ∀ a, (step G i * E) a 0 = if a = 0 then 1 else 0 := by
  intro a
  rw [left,h,h,ite_eq_right n,mul_zero,add_zero]


theorem flat (i : Index) : Valid (Matrix.of η) i ∧ next (Matrix.of η) i = Matrix.of η := by
  have a : sign i * (Matrix.of η) i i = 1 := by simp [η,signature]
  have b (j : Index) : factor (Matrix.of η) i j = 0 := by
    by_cases h : j = i
    · simp [h,factor,η,signature]
    · simp [factor,h,η]
  have e : step (Matrix.of η) i = 1 := by
    ext j k
    simp [step,b]
  exact ⟨by rw [Valid,a]; norm_num,by simp [next,e]⟩
end Gravity.TorusPivot
