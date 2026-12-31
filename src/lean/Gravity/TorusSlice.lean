module
public import Gravity.TorusTetrad

/-! The Gram–Schmidt pivots are positive on a spacelike slice.
The normal pivot is minus the square of the lapse. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusSlice
open HarmonicJets TorusCoordinates TorusPivot TorusOrthogonal
open scoped Matrix

def Spacelike (G : Mat) := ∀ x : Vec, x 0 = 0 → x ≠ 0 → 0 < x ⬝ᵥ G *ᵥ x

variable {G : Mat} {i : Index}

theorem positive (p : Spacelike G) (ne : i ≠ 0) : Valid G i := by
  have h := p (Pi.single i 1) (by simp [Ne.symm ne]) (by simp)
  simpa [Valid,sign,ne,Matrix.mulVec_single_one,single_dotProduct] using h

theorem inverseStep (p : Valid G i) : ∃ R : Mat, step G i * R = 1 := by
  let a := 1 + factor G i i
  have h : a ≠ 0 := by
    have e : a = (Real.sqrt (sign i * G i i))⁻¹ := by simp [a,factor]
    rw [e]
    exact inv_ne_zero (Real.sqrt_pos.mpr p).ne'
  refine ⟨1 - Matrix.of (fun b c => if i = c then factor G i b / a else 0),?_⟩
  ext b c
  rw [TorusPivot.left]
  by_cases k : i = c
  · subst c
    simp only [Matrix.sub_apply,Matrix.of_apply,ite_true,Matrix.one_apply_eq]
    field_simp
    unfold a
    ring
  · simp [Matrix.one_apply,k]

theorem quadratic (G E : Mat) (x : Vec) :
    x ⬝ᵥ (E * G * Eᵀ) *ᵥ x = (Eᵀ *ᵥ x) ⬝ᵥ G *ᵥ (Eᵀ *ᵥ x) := by
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec x E,
    Matrix.mulVec_transpose]

theorem subspace (p : Spacelike G) (ne : i ≠ 0) : Spacelike (TorusPivot.next G i) := by
  have a := positive p ne
  obtain ⟨R,hR⟩ := inverseStep a
  intro x h nz
  rw [TorusPivot.next,quadratic]
  apply p
  · have eq (b : Index) : step G i b 0 = if b = 0 then 1 else 0 := by
      simp [step,Matrix.one_apply,ne]
    simp [Matrix.mulVec,dotProduct,eq,h]
  · intro e
    have g := congrArg (fun v => Rᵀ *ᵥ v) e
    simp only [Matrix.mulVec_mulVec,← Matrix.transpose_mul,hR,
      Matrix.transpose_one,Matrix.one_mulVec,Matrix.mulVec_zero] at g
    exact nz g

theorem completed (p : Spacelike G) (s : Symmetric G) (i : Fin 3) :
    Row (third G) i.succ := by
  have a : Row (first G) 1 := normalize (positive p (by decide)) s
  have p₁ : Spacelike (first G) := subspace p (by decide)
  have b : Row (second G) 2 := normalize (positive p₁ (by decide)) (symmetric s 1)
  have p₂ : Spacelike (second G) := subspace p₁ (by decide)
  have c : Row (third G) 3 := normalize (positive p₂ (by decide)) (symmetric (symmetric s 1) 2)
  fin_cases i
  · exact preserve (i := 3) (preserve (i := 2) a (by decide)) (by decide)
  · exact preserve (i := 3) b (by decide)
  · exact c


theorem spatialInverse (p : Spacelike G) : ∃ R : Mat, spatial G * R = 1 := by
  have p₁ : Spacelike (first G) := subspace p (by decide)
  have p₂ : Spacelike (second G) := subspace p₁ (by decide)
  obtain ⟨R,a⟩ := inverseStep (i := 1) (positive p (by decide))
  obtain ⟨S,b⟩ := inverseStep (i := 2) (positive p₁ (by decide))
  obtain ⟨U,c⟩ := inverseStep (i := 3) (positive p₂ (by decide))
  refine ⟨R * (S * U),?_⟩
  rw [spatial,mul_one,mul_assoc,mul_assoc,← mul_assoc (step G 1),a,one_mul,
    ← mul_assoc (step (first G) 2),b,one_mul,c]

theorem spatialTime (G : Mat) : ∀ i, spatial G i 0 = if i = 0 then 1 else 0 := by
  have a : ∀ i, (1 : Mat) i 0 = if i = 0 then 1 else 0 := fun _ => Matrix.one_apply
  exact timeColumn (timeColumn (timeColumn a (i := 1) (by decide) G)
    (i := 2) (by decide) (first G)) (i := 3) (by decide) (second G)

theorem congruence (G : Mat) : third G = spatial G * G * (spatial G)ᵀ := by
  simp only [spatial,mul_one,third,second,first,TorusPivot.next,Matrix.transpose_mul,mul_assoc]

theorem normal (p : Spacelike G) (s : Symmetric G) (n : Vec) (h : n 0 = 1)
    (v : ℝ) (hn : G *ᵥ n = Pi.single 0 v) :
    third G 0 0 = v ∧ ∀ a, spatial G 0 a = n a := by
  obtain ⟨R,hR⟩ := spatialInverse p
  let y := Rᵀ *ᵥ n
  have hy : (spatial G)ᵀ *ᵥ y = n := by
    unfold y
    rw [Matrix.mulVec_mulVec,← Matrix.transpose_mul,
      mul_eq_one_comm.mp hR,Matrix.transpose_one,Matrix.one_mulVec]
  have y₀ : y 0 = 1 := by
    rw [← hy] at h
    simpa [Matrix.mulVec,dotProduct,spatialTime] using h
  have r : third G *ᵥ y = Pi.single 0 v := by
    rw [congruence,← Matrix.mulVec_mulVec,hy,← Matrix.mulVec_mulVec,hn]
    funext k
    simp [Matrix.mulVec,dotProduct,spatialTime,Pi.single_apply]
  have b : y = Pi.single 0 1 := by
    funext k
    cases k using Fin.cases with
    | zero => simpa using y₀
    | succ j =>
      have e := congrFun r j.succ
      have row (k) := completed p s j k
      simpa [Matrix.mulVec,dotProduct,row,η,sign] using e
  rw [b] at r hy
  constructor
  · simpa [Matrix.mulVec_single_one] using congrFun r 0
  · intro a
    simpa [Matrix.mulVec_single_one] using congrFun hy a

theorem domain (p : Spacelike G) (s : Symmetric G) (n : Vec) (h : n 0 = 1)
    (v : ℝ) (hv : v < 0) (hn : G *ᵥ n = Pi.single 0 v) : Domain G := by
  have p₁ : Spacelike (first G) := subspace p (by decide)
  have p₂ : Spacelike (second G) := subspace p₁ (by decide)
  refine ⟨positive p (by decide),positive p₁ (by decide),positive p₂ (by decide),?_⟩
  simpa [Valid,sign,(normal p s n h v hn).1] using hv

theorem timeRow (p : Spacelike G) (s : Symmetric G) (n : Vec) (h : n 0 = 1)
    (N : ℝ) (hN : 0 < N) (hn : G *ᵥ n = Pi.single 0 (-(N^2))) (j : Index) :
    (tetrad G).E 0 j = n j / N := by
  have ok := domain p s n h _ (by exact neg_neg_of_pos (pow_pos hN 2)) hn
  obtain ⟨a,b⟩ := normal p s n h _ hn
  rw [(TorusOrthogonal.value ok s).1,basis,TorusPivot.left,b j]
  simp only [factor,ite_true,sign,neg_one_mul,a,neg_neg,Real.sqrt_sq hN.le]
  ring
end Gravity.TorusSlice
