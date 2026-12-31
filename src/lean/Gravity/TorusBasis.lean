module
public import Gravity.TorusPalatini

/-! A constant change of basis at one jet. No derivative of the
chosen frame enters the Christoffel symbols. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusBasis
open HarmonicJets (Index Vec η sign)
open TorusCoordinates (Mat Tetrad Orthonormal)
open TorusPivot (Symmetric)
open TorusConnection TorusPalatini
open scoped Matrix

abbrev flat : Mat := Matrix.of η

def mix (E : Mat) (A : Tensor) (i : Index) : Mat := ∑ j, E i j • A j
def pull (e : Tetrad) (A : Tensor) (i : Index) := e.E * mix e.E A i * e.Eᵀ
def move (e : Tetrad) (C : Tensor) (i : Index) := e.Rᵀ * mix e.E C i * e.Eᵀ

variable {G : Mat} {A C : Tensor} {e : Tetrad}

theorem flatInv : flat⁻¹ = flat := Matrix.inv_eq_right_inv TorusOrthogonal.etaSquare

theorem flatSym : Symmetric flat := by
  intro i j
  by_cases h : i = j
  · rw [h]
  · simp [flat,η,h,Ne.symm h]

theorem diagonal (f : Index → Index → ℝ) : pair flat f = ∑ i, sign i * f i i := by
  simp [pair,flat,η]

theorem inverse (h : Orthonormal e G) : G⁻¹ = e.Eᵀ * flat * e.E := by
  apply Matrix.inv_eq_right_inv
  have t : e.E * (G * e.Eᵀ * flat) = 1 := by
    rw [← mul_assoc,← mul_assoc,h,TorusOrthogonal.etaSquare]
  simpa only [mul_assoc] using mul_eq_one_comm.mp t

theorem metric (h : Orthonormal e G) : G = e.R * flat * e.Rᵀ := by
  change G = e.R * Matrix.of η * e.Rᵀ
  rw [← h,← mul_assoc,← mul_assoc,e.left,one_mul,mul_assoc,
    ← Matrix.transpose_mul,e.left,Matrix.transpose_one,mul_one]

theorem dual (e : Tetrad) : e.Eᵀ * e.Rᵀ = 1 := by
  rw [← Matrix.transpose_mul,e.left,Matrix.transpose_one]

theorem unique (u : IsUnit G.det) (s : Symmetric G) (t : TorsionFree C)
    (k : ∀ i, A i = G * C i + (C i)ᵀ * G) : gamma G A = C := by
  have l (i : Index) : lower A i = G * C i := by
    ext j b
    simp only [lower,Matrix.of_apply,k,Matrix.add_apply,Matrix.mul_apply,Matrix.transpose_apply,
      ← Finset.sum_add_distrib,← Finset.sum_sub_distrib,Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [s a b,s a i,t b a i,t j a b,t j a i]
    ring
  funext i
  rw [gamma,l,← mul_assoc,Matrix.nonsing_inv_mul _ u,one_mul]

theorem transformed (e : Tetrad) (t : TorsionFree C) : TorsionFree (move e C) := by
  intro i j k
  have f (i k : Index) : move e C i j k =
      ∑ a, ∑ b, ∑ c, e.R a j * (e.E i c * C c a b) * e.E k b := by
    rw [move,mul_assoc]
    simp only [Matrix.mul_apply,Matrix.transpose_apply,mix,Matrix.sum_apply,
      Matrix.smul_apply,smul_eq_mul,Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [f,f]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by rw [t b a c]; ring

theorem connection (h : Orthonormal e G) (s : Symmetric G) (a : Sym A) :
    gamma flat (pull e A) = move e (gamma G A) := by
  have u : IsUnit G.det := by
    rw [TorusCoordinates.determinant e h]
    exact isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr (pow_ne_zero _
      (abs_pos.mp (TorusCoordinates.volume e))))
  refine unique (by rw [flat,TorusCoordinates.etaDet]; simp) flatSym
    (transformed e (torsion G a)) ?_
  intro i
  have l : mix e.E A i = G * mix e.E (gamma G A) i + (mix e.E (gamma G A) i)ᵀ * G := by
    simp only [mix,Finset.mul_sum,Matrix.transpose_sum,Matrix.transpose_smul,Finset.sum_mul,
      Matrix.mul_smul,Matrix.smul_mul,← Finset.sum_add_distrib,← smul_add,← compatible u s a]
  rw [pull,l,move,show flat = e.E * G * e.Eᵀ from h.symm,Matrix.transpose_mul,
    Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_transpose]
  simp only [mul_add,add_mul,← mul_assoc]
  rw [mul_assoc (e.E * G) e.Eᵀ,dual,mul_one,mul_assoc (e.E * _) e.R,e.left,mul_one]


theorem trace (e : Tetrad) (C : Tensor) (i : Index) :
    (move e C i).trace = ∑ j, e.E i j * (C j).trace := by
  rw [move,Matrix.trace_mul_comm,← mul_assoc,dual,one_mul]
  simp [mix,Matrix.trace_sum]

theorem product (e : Tetrad) (C D : Tensor) (i j : Index) :
    (move e C i * move e D j).trace = (mix e.E C i * mix e.E D j).trace := by
  rw [move,move,← mul_assoc,← mul_assoc,mul_assoc (e.Rᵀ * _) e.Eᵀ,dual,mul_one,
    Matrix.trace_mul_comm,← mul_assoc,← mul_assoc,dual,one_mul]

theorem sumPair (h : Orthonormal e G) (f : Index → Index → ℝ) :
    (∑ a, sign a * ∑ i, ∑ j, e.E a i * e.E a j * f i j) = pair G⁻¹ f := by
  have x (i j : Index) : G⁻¹ i j = ∑ a, sign a * e.E a i * e.E a j := by
    rw [inverse h,Matrix.mul_apply]
    simp [Matrix.mul_apply,flat,η,mul_comm]
  simp only [pair,x,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem first (h : Orthonormal e G) (C D : Tensor) :
    TorusPalatini.first flat (move e C) (move e D) = TorusPalatini.first G⁻¹ C D := by
  rw [TorusPalatini.first,diagonal,TorusPalatini.first,← sumPair h]
  simp only [product,mix,Finset.sum_mul,Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul,mul_assoc]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem contractedPair (s : Symmetric G) (C : Tensor) (a : Index) :
    contracted G C a = pair G (fun i j => C i a j) := by
  simp only [contracted,pair,Matrix.mul_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [s j i,mul_comm]

theorem contraction (h : Orthonormal e G) (s : Symmetric G) (C : Tensor) :
    contracted flat (move e C) = e.Rᵀ *ᵥ contracted G⁻¹ C := by
  funext a
  rw [contractedPair flatSym,diagonal,Matrix.mulVec,dotProduct]
  have x (i : Index) : move e C i a i =
      ∑ b, e.R b a * ∑ j, ∑ k, e.E i j * e.E i k * C j b k := by
    rw [move,mul_assoc]
    simp only [Matrix.mul_apply,Matrix.transpose_apply,mix,Matrix.sum_apply,
      Matrix.smul_apply,smul_eq_mul,Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => ?_
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [x,contractedPair (symInv s),← sumPair h,Matrix.transpose_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem second (h : Orthonormal e G) (s : Symmetric G) (C D : Tensor) :
    TorusPalatini.second flat (move e C) (move e D) = TorusPalatini.second G⁻¹ C D := by
  rw [lowerTrace flatSym,lowerTrace (symInv s),contraction h s]
  let v := fun j => (D j).trace
  have m : (fun i => (move e D i).trace) = e.E *ᵥ v := funext (trace e D)
  change (e.Rᵀ *ᵥ contracted G⁻¹ C) ⬝ᵥ (fun i => (move e D i).trace) = contracted G⁻¹ C ⬝ᵥ v
  rw [m,Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,Matrix.mulVec_mulVec,dual,Matrix.one_mulVec]

theorem quadratic (h : Orthonormal e G) (s : Symmetric G) (C : Tensor) :
    quad flat (move e C) (move e C) = quad G⁻¹ C C := by
  rw [quad,first h,second h s,quad]

theorem norm (h : Orthonormal e G) (s : Symmetric G) (C : Tensor) :
    let u := contracted flat (move e C)
    let v := contracted G⁻¹ C
    u ⬝ᵥ flat *ᵥ u = v ⬝ᵥ G *ᵥ v := by
  dsimp only
  rw [contraction h s,dotProduct_comm,Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,
    Matrix.transpose_transpose,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,
    ← metric h,dotProduct_comm]

theorem scalar (h : Orthonormal e G) (w : Vec) :
    (e.E *ᵥ w) ⬝ᵥ flat *ᵥ (e.E *ᵥ w) = w ⬝ᵥ G⁻¹ *ᵥ w := by
  rw [dotProduct_comm,Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,
    Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,← inverse h,dotProduct_comm]
end Gravity.TorusBasis
