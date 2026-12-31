module
public import Gravity.TorusMatter

/-! The measured coefficients in the ADM split follow from the
scalar part of the same pointwise Hamiltonian. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusScalarEnergy
open TorusCoordinates TorusADM TorusPivot TorusMatter
open HarmonicJets (Vec)
open HarmonicCone (gram)
open ScalarLocalization (quadratic)
open scoped Matrix

def pull (G : Mat) (k : Shift) : Vec := ∑ i, k i • cov G i.succ

theorem leftSum (k : Shift) (f : Fin 3 → Vec) (y : Vec) :
    gram (∑ i, k i • f i) y = ∑ i, k i * gram (f i) y := by
  simp only [HarmonicCone.gram,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem rightSum (k : Shift) (f : Fin 3 → Vec) (y : Vec) :
    gram y (∑ i, k i • f i) = ∑ i, k i * gram y (f i) := by
  rw [symmetry,leftSum]
  exact Finset.sum_congr rfl fun _ _ => by rw [symmetry]

variable {G : Mat} {N : ℝ} {β : Shift}

theorem timeValue (a : Split G N β) (s : Symmetric G) (k : Shift) :
    gram (cov G 0) (pull G k) = (β ⬝ᵥ k) / N^2 := by
  rw [pull,rightSum,dotProduct,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [TorusADM.gram a s,inverseTime a s]
  simp only [normal,Fin.cons_succ,Pi.neg_apply,neg_neg]
  ring

theorem spaceValue (a : Split G N β) (s : Symmetric G) (k : Shift) :
    gram (pull G k) (pull G k) = quadratic (space G)⁻¹ k - (β ⬝ᵥ k)^2 / N^2 := by
  rw [pull,leftSum,quadratic,pow_two (β ⬝ᵥ k),dotProduct,Finset.sum_mul,Finset.sum_div,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [rightSum,Finset.mul_sum,Finset.mul_sum,Finset.sum_div,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [TorusADM.gram a s,inverseSpace a s]
  ring

structure Coeff where
  A : ℝ
  shift : Shift
  D : Spatial

def fromADM (G : Mat) (N : ℝ) (β : Shift) : Coeff :=
  let r := Real.sqrt (space G).det
  ⟨N/r,β,(N*r) • (space G)⁻¹⟩

def response (c : Coeff) (b : ℝ) (k : Shift) :=
  c.A * b^2 + 2*b*(c.shift ⬝ᵥ k) + quadratic c.D k

theorem scaled (Q : Spatial) (r : ℝ) (k : Shift) :
    quadratic (r • Q) k = r * quadratic Q k := by
  simp [quadratic,Finset.mul_sum,mul_assoc]

theorem value (a : Split G N β) (s : Symmetric G) (b : ℝ) (k : Shift) :
    scalarEnergy |(TorusOrthogonal.tetrad G).R.det| (cov G 0) (pull G k) b =
    response (fromADM G N β) b k / 2 := by
  rw [scalarEnergy,spaceValue a s,timeValue a s,TorusADM.volume a s,timeSquare a s]
  simp only [response,fromADM,scaled]
  have p := a.lapse
  have q := Real.sqrt_pos.mpr a.positive.det_pos
  field_simp
  ring


theorem quadraticCentral (Q : Spatial) (u k : Shift) (a : ℝ) :
    quadratic Q (u + a • k) + quadratic Q (u + (-a) • k) - 2 * quadratic Q u =
      2*a^2 * quadratic Q k := by
  simp only [quadratic,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem central (c : Coeff) (b p a : ℝ) (u k : Shift) :
    response c (b + a*p) (u + a • k) / 2 +
      response c (b + (-a)*p) (u + (-a) • k) / 2 - 2 * (response c b u / 2) =
    a^2 * response c p k := by
  simp only [response,dotProduct_add,dotProduct_smul,smul_eq_mul]
  linear_combination quadraticCentral c.D u k a / 2
end Gravity.TorusScalarEnergy
