module
public import Gravity.TorusPivot

/-! Normalize the three spatial directions before the future normal.
The coframe is obtained from the orthogonality identity. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusOrthogonal
open HarmonicJets TorusCoordinates TorusPivot
open scoped Matrix

def first (G : Mat) := TorusPivot.next G 1
def second (G : Mat) := TorusPivot.next (first G) 2
def third (G : Mat) := TorusPivot.next (second G) 3

structure Domain (G : Mat) : Prop where
  one : Valid G 1
  two : Valid (first G) 2
  three : Valid (second G) 3
  normal : Valid (third G) 0

def spatial (G : Mat) :=
  step (second G) 3 * (step (first G) 2 * (step G 1 * 1))
def basis (G : Mat) := step (third G) 0 * spatial G
def coframe (G : Mat) := G * (basis G)ᵀ * Matrix.of η

variable {G : Mat}

theorem flat : Domain (Matrix.of η) := by
  have r (i) := (TorusPivot.flat i).2
  constructor
  · exact (TorusPivot.flat _).1
  all_goals simp only [third,second,first,r]; exact (TorusPivot.flat _).1

theorem spatialRows (d : Domain G) (s : Symmetric G) (i : Fin 3) : Row (third G) i.succ := by
  have a : Row (first G) 1 := normalize d.one s
  have b : Row (second G) 2 := normalize d.two (symmetric s 1)
  have c : Row (third G) 3 := normalize d.three (symmetric (symmetric s 1) 2)
  fin_cases i
  · exact preserve (i := 3) (preserve (i := 2) a (by decide)) (by decide)
  · exact preserve (i := 3) b (by decide)
  · exact c

theorem diagonal (d : Domain G) (s : Symmetric G) :
    TorusPivot.next (third G) 0 = Matrix.of η := by
  ext i j
  cases i using Fin.cases with
  | zero => exact normalize d.normal (symmetric (symmetric (symmetric s 1) 2) 3) j
  | succ i => exact preserve (spatialRows d s i) (Fin.succ_ne_zero i) j

theorem orthogonal (d : Domain G) (s : Symmetric G) :
    basis G * G * (basis G)ᵀ = Matrix.of η := by
  rw [← diagonal d s]
  simp only [basis,spatial,mul_one,third,second,first,TorusPivot.next,
    Matrix.transpose_mul,mul_assoc]

theorem etaSquare : Matrix.of η * Matrix.of η = 1 := by
  ext i j
  simp [Matrix.mul_apply,η,Matrix.one_apply]
  by_cases h : i = j <;> simp [h,signature]

theorem inverse (d : Domain G) (s : Symmetric G) :
    coframe G * basis G = 1 := by
  apply mul_eq_one_comm.mp
  rw [coframe,← mul_assoc,← mul_assoc,orthogonal d s,etaSquare]

theorem coordinates (d : Domain G) (s : Symmetric G) :
    basis G 0 0 = (Real.sqrt (sign 0 * third G 0 0))⁻¹ ∧
    ∀ i : Fin 3, basis G i.succ 0 = 0 := by
  have h : ∀ a, (1 : Mat) a 0 = if a = 0 then 1 else 0 := fun _ => Matrix.one_apply
  have e : ∀ a, spatial G a 0 = if a = 0 then 1 else 0 :=
    timeColumn (timeColumn (timeColumn h (i := 1) (by decide) G)
      (i := 2) (by decide) (first G)) (i := 3) (by decide) (second G)
  constructor
  · rw [basis,TorusPivot.left,e]
    simp [factor]
  · intro i
    have z : third G i.succ 0 = 0 := by rw [spatialRows d s i]; simp [η]
    rw [basis,TorusPivot.left,e]
    simp [factor,z]


open Classical in
def tetrad (G : Mat) : Tetrad :=
  if h : Domain G ∧ Symmetric G then ⟨basis G,coframe G,inverse h.1 h.2⟩
  else ⟨1,1,one_mul _⟩

theorem value (d : Domain G) (s : Symmetric G) :
    (tetrad G).E = basis G ∧ (tetrad G).R = coframe G := by
  simp [tetrad,d,s]

theorem frameLaw (d : Domain G) (s : Symmetric G) :
    Orthonormal (tetrad G) G ∧ HarmonicSymbol.squared (time (tetrad G)) < 0 := by
  have e := (value d s).1
  constructor
  · rw [TorusCoordinates.Orthonormal,e,orthogonal d s]
  · apply TorusCoordinates.lapse _ (Real.sqrt_pos.mpr d.normal)
    · rw [e]; exact (coordinates d s).1
    · rw [e]; exact (coordinates d s).2
end Gravity.TorusOrthogonal
