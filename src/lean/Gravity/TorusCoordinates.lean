module
public import Gravity.TorusFrame
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Frobenius coordinates for the ten symmetric components and the
scalar. A tetrad acts on the two metric indices by congruence. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusCoordinates
open TorusFrame HarmonicDensity HarmonicJets
open scoped Matrix

abbrev Mat := Matrix Index Index ℝ

def order : Index → Index → Fin 11 :=
  ![![0,4,5,6], ![4,1,7,8], ![5,7,2,9], ![6,8,9,3]]

def scale (i j : Index) : ℝ := if i = j then 1 else Real.sqrt 2

def raw : Components →ₗ[ℝ] Value where
  toFun u := (fun i j => u (order i j) / scale i j,u 10)
  map_add' u v := by
    apply Prod.ext
    · funext i j; exact add_div _ _ _
    · rfl
  map_smul' a u := by
    apply Prod.ext
    · funext i j; exact mul_div_assoc _ _ _
    · rfl

def pack : Value →ₗ[ℝ] Components where
  toFun u := ![u.1 0 0,u.1 1 1,u.1 2 2,u.1 3 3,Real.sqrt 2 * u.1 0 1,
    Real.sqrt 2 * u.1 0 2,Real.sqrt 2 * u.1 0 3,Real.sqrt 2 * u.1 1 2,
    Real.sqrt 2 * u.1 1 3,Real.sqrt 2 * u.1 2 3,u.2]
  map_add' u v := by
    funext i
    fin_cases i <;> simp [mul_add]
  map_smul' a u := by
    funext i
    fin_cases i <;> simp [mul_left_comm]

theorem sym (u : Components) : Sym (raw u) := by
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

theorem left (u : Components) : pack (raw u) = u := by
  funext i
  fin_cases i <;> simp [pack,raw,order,scale,mul_div_cancel₀ _ (by positivity : Real.sqrt 2 ≠ 0)]

theorem right {u : Value} (h : Sym u) : raw (pack u) = u := by
  apply Prod.ext
  · funext i j
    fin_cases i <;> fin_cases j <;>
      simp [pack,raw,order,scale] <;> exact h _ _
  · rfl

theorem frobenius (u v : Components) :
    (∑ i, ∑ j, (raw u).1 i j * (raw v).1 i j) + (raw u).2 * (raw v).2 =
    ∑ i, u i * v i := by
  have eq (a b : ℝ) : a / Real.sqrt 2 * (b / Real.sqrt 2) = a*b/2 := by
    rw [div_mul_div_comm,← sq,Real.sq_sqrt (by norm_num)]
  simp only [raw,LinearMap.coe_mk,AddHom.coe_mk]
  simp [Fin.sum_univ_succ,order,scale,eq]
  ring

def entries (A : Mat) : Two := fun i j => A i j

def transform (E : Mat) : Value →ₗ[ℝ] Value where
  toFun u := (entries (E * Matrix.of u.1 * Eᵀ),u.2)
  map_add' u v := by
    apply Prod.ext
    · change entries (E * (Matrix.of u.1 + Matrix.of v.1) * Eᵀ) = _
      rw [mul_add,add_mul]
      rfl
    · rfl
  map_smul' a u := by
    apply Prod.ext
    · change entries (E * (a • Matrix.of u.1) * Eᵀ) = _
      rw [Matrix.mul_smul,Matrix.smul_mul]
      rfl
    · rfl

theorem inverse {E R : Mat} (h : R * E = 1) (u : Value) :
    transform R (transform E u) = u := by
  apply Prod.ext
  · change entries (R * (E * Matrix.of u.1 * Eᵀ) * Rᵀ) = _
    rw [← mul_assoc,← mul_assoc,h,one_mul,mul_assoc,← Matrix.transpose_mul,h,Matrix.transpose_one,
      mul_one]
    rfl
  · rfl

theorem symmetric (E : Mat) {u : Value} (h : Sym u) : Sym (transform E u) := by
  have e : (Matrix.of u.1)ᵀ = Matrix.of u.1 := Matrix.ext fun i j => h j i
  have eq : (E * Matrix.of u.1 * Eᵀ)ᵀ = E * Matrix.of u.1 * Eᵀ := by
    rw [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_mul,e,mul_assoc]
  exact fun i j => congrArg (fun m : Mat => m j i) eq

structure Tetrad where
  E : Mat
  R : Mat
  left : R * E = 1

def frame (e : Tetrad) : Frame where
  forward := (transform e.E).comp raw
  back := pack.comp (transform e.R)
  symmetric u := symmetric e.E (sym u)
  left u := by
    simp only [LinearMap.comp_apply,inverse e.left,left]

theorem volume (e : Tetrad) : 0 < |e.R.det| := by
  have a := congrArg Matrix.det e.left
  rw [Matrix.det_mul,Matrix.det_one] at a
  exact abs_pos.mpr (left_ne_zero_of_mul_eq_one a)


def metric (s : ℕ) (q : TorusModes.H) (x : TorusParseval.Torus) : Mat :=
  Matrix.of η + Matrix.of (raw (read (s+1) q x)).1

theorem etaDet : (Matrix.of η).det = -1 := by
  have e : Matrix.of η = Matrix.diagonal sign := by
    apply Matrix.ext
    intro i j
    by_cases h : i = j
    · subst j; simp [η]
    · simp [η,h]
  rw [e,Matrix.det_diagonal]
  norm_num [Fin.prod_univ_succ,sign]

def Orthonormal (e : Tetrad) (g : Mat) := e.E * g * e.Eᵀ = Matrix.of η

theorem determinant (e : Tetrad) {g : Mat} (h : Orthonormal e g) :
    g.det = -e.R.det^2 := by
  have a := congrArg Matrix.det e.left
  rw [Matrix.det_mul,Matrix.det_one] at a
  unfold Orthonormal at h
  have b := congrArg Matrix.det h
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,etaDet] at b
  calc
    _ = (e.R.det * e.E.det)^2 * g.det := by rw [a]; ring
    _ = e.R.det^2 * (e.E.det * g.det * e.E.det) := by ring
    _ = _ := by rw [b]; ring

theorem volumeLaw (e : Tetrad) {g : Mat} (h : Orthonormal e g) :
    Real.sqrt (-g.det) = |e.R.det| := by
  rw [determinant e h,neg_neg,Real.sqrt_sq_eq_abs]

def time (e : Tetrad) : Vec := fun i => e.E i 0

theorem lapse (e : Tetrad) {N : ℝ} (hp : 0 < N)
    (normal : e.E 0 0 = N⁻¹) (tangent : ∀ i : Fin 3, e.E i.succ 0 = 0) :
    HarmonicSymbol.squared (time e) < 0 := by
  simp [HarmonicSymbol.squared,Fin.sum_univ_succ,time,sign,tangent,normal]
  positivity
end Gravity.TorusCoordinates
