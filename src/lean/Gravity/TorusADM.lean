module
public import Gravity.TorusSlice
public import Gravity.TorusConcrete

/-! ADM data suffice for the frame construction. Identify the time
row, the signature and the volume without assuming a tetrad. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusADM
open HarmonicJets TorusCoordinates TorusPivot TorusOrthogonal
open scoped Matrix

abbrev Spatial := Matrix (Fin 3) (Fin 3) ℝ
abbrev Shift := Fin 3 → ℝ

def space (G : Mat) : Spatial := G.submatrix Fin.succ Fin.succ
def normal (β : Shift) : Vec := Fin.cons 1 (-β)

structure Split (G : Mat) (N : ℝ) (β : Shift) : Prop where
  lapse : 0 < N
  positive : (space G).PosDef
  shift : ∀ i : Fin 3, G i.succ 0 = (space G *ᵥ β) i
  time : G 0 0 = -(N^2) + β ⬝ᵥ space G *ᵥ β

variable {G : Mat} {N : ℝ} {β : Shift}

theorem spacelike (p : (space G).PosDef) : TorusSlice.Spacelike G := by
  intro x h nz
  let y : Shift := fun i => x i.succ
  have ne : y ≠ 0 := by
    intro a
    apply nz
    funext k
    cases k using Fin.cases with
    | zero => exact h
    | succ j => exact congrFun a j
  have b := p.dotProduct_mulVec_pos ne
  simp only [star_trivial] at b
  simp only [dotProduct,Matrix.mulVec,Fin.sum_univ_succ,h,mul_zero,zero_mul,zero_add]
  exact b

theorem normalValue (a : Split G N β) (s : Symmetric G) :
    G *ᵥ normal β = Pi.single 0 (-(N^2)) := by
  funext k
  cases k using Fin.cases with
  | zero =>
    have b (i : Fin 3) : G 0 i.succ = (space G *ᵥ β) i := (s _ _).trans (a.shift i)
    rw [Pi.single_eq_same]
    change (∑ i, G 0 i * normal β i) = _
    rw [Fin.sum_univ_succ,a.time]
    simp only [normal,Fin.cons_zero,Fin.cons_succ,Pi.neg_apply,mul_one,b,mul_neg,
      Finset.sum_neg_distrib]
    rw [dotProduct_comm β]
    unfold dotProduct
    ring
  | succ j =>
    rw [Pi.single_eq_of_ne (Fin.succ_ne_zero j)]
    change (∑ i, G j.succ i * normal β i) = _
    rw [Fin.sum_univ_succ,a.shift]
    simp [normal,Matrix.mulVec,dotProduct,space]

theorem domain (a : Split G N β) (s : Symmetric G) : Domain G :=
  TorusSlice.domain (spacelike a.positive) s (normal β) (by simp [normal])
    _ (neg_neg_of_pos (pow_pos a.lapse 2)) (normalValue a s)

theorem row (a : Split G N β) (s : Symmetric G) (j : Index) :
    (tetrad G).E 0 j = normal β j / N :=
  TorusSlice.timeRow (spacelike a.positive) s (normal β) (by simp [normal])
    N a.lapse (normalValue a s) j

def change (β : Shift) : Mat :=
  Matrix.of fun i j => if j = 0 then normal β i else (1 : Mat) i j

theorem changeDet (β : Shift) : (change β).det = 1 := by
  have r : space (change β) = 1 := by ext i j; simp [space,change,Matrix.one_apply]
  rw [Matrix.det_succ_row_zero,Finset.sum_eq_single 0]
  · rw [Fin.succAbove_zero,← space,r]
    simp [change,normal]
  · intro i _ hi
    simp [change,hi,Matrix.one_apply,Ne.symm hi]
  · simp

theorem determinant (a : Split G N β) (s : Symmetric G) :
    G.det = -(N^2) * (space G).det := by
  have z (i : Index) : (G * change β) i 0 = (Pi.single 0 (-(N^2)) : Vec) i := by
    rw [← normalValue a s]
    simp [Matrix.mul_apply,change,Matrix.mulVec,dotProduct]
  have e : space (G * change β) = space G := by
    ext i j
    simp [space,change,Matrix.mul_apply,Matrix.one_apply]
  rw [← mul_one G.det,← changeDet β,← Matrix.det_mul,Matrix.det_succ_column_zero,
    Finset.sum_eq_single 0]
  · rw [Fin.succAbove_zero,← space,e,z]
    simp
  · intro i _ hi
    simp [z,hi]
  · simp

theorem volume (a : Split G N β) (s : Symmetric G) :
    |(tetrad G).R.det| = N * Real.sqrt (space G).det := by
  rw [← volumeLaw _ (frameLaw (domain a s) s).1,determinant a s,neg_mul,neg_neg,
    Real.sqrt_mul (by positivity),Real.sqrt_sq a.lapse.le]


theorem chart {v : TorusFrame.Components} (a : Split (TorusLocal.metric v) N β) :
    TorusTetrad.chart v := domain a (TorusTetrad.symmetry v)

theorem inverse (a : Split G N β) (s : Symmetric G) (i j : Index) :
    G⁻¹ i j = HarmonicCone.gram (fun k => (tetrad G).E k i) (fun k => (tetrad G).E k j) := by
  let E := (tetrad G).E
  have h : E * G * Eᵀ = Matrix.of η := (frameLaw (domain a s) s).1
  have b : G * (Eᵀ * Matrix.of η * E) = 1 := by
    have c : E * (G * Eᵀ * Matrix.of η) = 1 := by
      rw [← mul_assoc,← mul_assoc,h,etaSquare]
    simpa only [mul_assoc] using mul_eq_one_comm.mp c
  have u (r k : Index) : (Eᵀ * Matrix.of η) r k = sign k * E k r := by
    simp [Matrix.mul_apply,η,mul_comm]
  rw [Matrix.inv_eq_right_inv b,Matrix.mul_apply]
  simp only [u]
  rfl

theorem inverseTime (a : Split G N β) (s : Symmetric G) (j : Index) :
    G⁻¹ 0 j = -normal β j / N^2 := by
  have z (i : Fin 3) : (tetrad G).E i.succ 0 = 0 := by
    rw [(TorusOrthogonal.value (domain a s) s).1]
    exact (coordinates (domain a s) s).2 i
  rw [inverse a s,HarmonicCone.gram,Fin.sum_univ_succ]
  simp only [row a s,z,zero_mul,mul_zero,Finset.sum_const_zero,add_zero,
    show normal β 0 = 1 by simp [normal],show sign 0 = -1 by simp [sign]]
  ring

theorem invertible (a : Split G N β) (s : Symmetric G) : IsUnit G.det := by
  rw [determinant a s,isUnit_iff_ne_zero]
  exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ a.lapse.ne')) a.positive.det_pos.ne'

theorem inverseSpace (a : Split G N β) (s : Symmetric G) (i j : Fin 3) :
    G⁻¹ i.succ j.succ = (space G)⁻¹ i j - β i * β j / N^2 := by
  let Q : Spatial := Matrix.of (fun k l => G⁻¹ k.succ l.succ + β k * β l / N^2)
  have e : space G * Q = 1 := by
    ext k l
    have h := congrArg (fun M : Mat => M k.succ l.succ)
      (Matrix.mul_nonsing_inv G (invertible a s))
    change (G * G⁻¹) k.succ l.succ = (1 : Mat) k.succ l.succ at h
    rw [Matrix.mul_apply,Fin.sum_univ_succ,a.shift,inverseTime a s] at h
    simp only [normal,Fin.cons_succ,Pi.neg_apply,neg_neg,Matrix.one_apply,Fin.succ_inj] at h
    rw [Matrix.mul_apply,Matrix.one_apply,← h,add_comm]
    simp only [Q,Matrix.of_apply,mul_add,Finset.sum_add_distrib,Matrix.mulVec,dotProduct,
      Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [Matrix.inv_eq_right_inv e]
  exact (add_sub_cancel_right _ _).symm

theorem inverseSym (a : Split G N β) (s : Symmetric G) (i j : Index) :
    G⁻¹ i j = G⁻¹ j i := by
  rw [inverse a s,inverse a s]
  exact Finset.sum_congr rfl fun _ _ => by ring

def cov (G : Mat) (i : Index) : Vec := fun k => (tetrad G).E k i

theorem gram (a : Split G N β) (s : Symmetric G) (i j : Index) :
    HarmonicCone.gram (cov G i) (cov G j) = G⁻¹ i j := (inverse a s i j).symm

theorem timeSquare (a : Split G N β) (s : Symmetric G) :
    HarmonicSymbol.squared (cov G 0) = -1 / N^2 := by
  rw [← HarmonicCone.square,gram a s,inverseTime a s]
  simp [normal]

theorem lapse (a : Split G N β) (s : Symmetric G) :
    HarmonicCone.lapse (cov G 0) = N := by
  rw [HarmonicCone.lapse,timeSquare a s,div_div_eq_mul_div]
  have k := a.lapse
  simp [Real.sqrt_sq k.le]

theorem shift (a : Split G N β) (s : Symmetric G) (i : Fin 3) :
    HarmonicCone.shift (cov G 0) (cov G i.succ) = β i := by
  rw [HarmonicCone.shift,timeSquare a s,gram a s,inverseTime a s]
  have k := a.lapse
  simp only [normal,Fin.cons_succ,Pi.neg_apply,neg_neg]
  field_simp

theorem spatial (a : Split G N β) (s : Symmetric G) (i j : Fin 3) :
    HarmonicCone.inverse (cov G 0) (cov G i.succ) (cov G j.succ) = (space G)⁻¹ i j := by
  simp only [HarmonicCone.inverse,timeSquare a s,gram a s,
    inverseSpace a s,inverseTime a s,normal,Fin.cons_succ,Pi.neg_apply,neg_neg]
  have k := a.lapse
  field_simp
  ring
end Gravity.TorusADM
