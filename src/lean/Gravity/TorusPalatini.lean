module
public import Gravity.TorusConnection

/-! Algebraic Palatini identity for a torsion-free test connection.
The first-order density is stationary in the connection variables
at the compatible connection, off shell. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusPalatini
open HarmonicJets (Index Vec)
open TorusCoordinates (Mat)
open TorusPivot (Symmetric)
open TorusDensitized TorusConnection
open scoped Matrix

def pair (M : Mat) (f : Index → Index → ℝ) := ∑ i, ∑ j, M i j * f i j
def first (M : Mat) (C D : Tensor) := pair M fun i j => (C i * D j).trace
def second (M : Mat) (C D : Tensor) := pair M fun i j => ∑ k, C i k j * (D k).trace
def quad (M : Mat) (C D : Tensor) := first M C D - second M C D
def link (P D : Tensor) := ∑ k, pair (P k) fun i j => D i k j
def boundary (P D : Tensor) := link P D - ∑ i, div P i * (D i).trace

variable {G M : Mat} {C D A : Tensor}

theorem firstSym (s : Symmetric M) (C D : Tensor) : first M C D = first M D C := by
  unfold first pair
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    by dsimp only; rw [s j i,Matrix.trace_mul_comm]

theorem lowerTrace (s : Symmetric M) (C D : Tensor) :
    second M C D = ∑ k, contracted M C k * (D k).trace := by
  simp only [second,pair,contracted,Matrix.mul_apply,Finset.mul_sum,Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by rw [s j i]; ring

theorem exchange (f : Index → Index → Index → Index → ℝ) :
    (∑ k, ∑ i, ∑ j, ∑ b, f k i j b) = ∑ b, ∑ j, ∑ i, ∑ k, f k i j b := by
  rw [Finset.sum_comm]
  conv_lhs => enter [2,i]; rw [Finset.sum_comm]; enter [2,j]; rw [Finset.sum_comm]
  conv_lhs => enter [2,i]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem leg (M : Mat) (c : TorsionFree C) (d : TorsionFree D) :
    (∑ k, ∑ i, ∑ j, (C k * M) i j * D i k j) = first M C D := by
  simp only [first,pair,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Finset.mul_sum,Finset.sum_mul]
  rw [exchange]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [c k i b,d i k j]
  ring

theorem other (s : Symmetric M) (c : TorsionFree C) (d : TorsionFree D) :
    (∑ k, ∑ i, ∑ j, (M * (C k)ᵀ) i j * D i k j) = first M C D := by
  rw [← leg M c d]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have e : (M * (C k)ᵀ) j i = (C k * M) i j := by
    change (M * (C k)ᵀ)ᵀ i j = _
    rw [Matrix.transpose_mul,Matrix.transpose_transpose,transpose s]
  rw [e,d j k i]

theorem compatiblePair (h : G.det < 0) (s : Symmetric G) (a : Sym A) (d : TorsionFree D) :
    boundary (change G A) D =
      -(quad (H G) (gamma G A) D + quad (H G) D (gamma G A)) := by
  let C := gamma G A
  let M := H G
  have l : (∑ k, ∑ i, ∑ j, (C k).trace * M i j * D i k j) = second M D C := by
    unfold second pair
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have t := torsion G a
  have e : link (change G A) D = second M D C - (first M C D + first M C D) := by
    simp only [link,pair,derivative h s a,Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,
      smul_eq_mul,sub_mul,add_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib,
      leg _ t d,other (symH s) t d]
    rw [l]
  rw [boundary,e,contractedDerivative h s a,quad,quad,firstSym (symH s) D,
    lowerTrace (symH s) (gamma G A) D]
  simp only [Pi.neg_apply,neg_mul,Finset.sum_neg_distrib,M,C]
  ring


theorem leftSub (M : Mat) (C D E : Tensor) :
    quad M (C - D) E = quad M C E - quad M D E := by
  simp only [quad,first,second,pair,Pi.sub_apply,sub_mul,Matrix.trace_sub,Matrix.sub_apply,
    Finset.sum_sub_distrib,mul_sub]
  ring

theorem rightSub (M : Mat) (C D E : Tensor) :
    quad M C (D - E) = quad M C D - quad M C E := by
  simp only [quad,first,second,pair,Pi.sub_apply,mul_sub,Matrix.trace_sub,Finset.sum_sub_distrib]
  ring

def connectionPart (M : Mat) (P C : Tensor) := -quad M C C - boundary P C

theorem stationary (h : G.det < 0) (s : Symmetric G) (a : Sym A) (d : TorsionFree D) :
    quad (H G) (gamma G A) (gamma G A) =
      connectionPart (H G) (change G A) D +
        quad (H G) (gamma G A - D) (gamma G A - D) := by
  rw [connectionPart,compatiblePair h s a d,leftSub,rightSub,rightSub]
  ring

def gaugePart (M : Mat) (P : Tensor) (w : Vec) := w ⬝ᵥ M *ᵥ w / 2 + w ⬝ᵥ div P

theorem dual (s : Symmetric M) (x y : Vec) : x ⬝ᵥ M *ᵥ y = y ⬝ᵥ M *ᵥ x := by
  rw [dotProduct_comm,Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,transpose s]

theorem stationaryGauge (u : IsUnit M.det) (s : Symmetric M) (P : Tensor) (w : Vec) :
    let c := clock M P;
    -(c ⬝ᵥ M *ᵥ c) / 2 = gaugePart M P w - (c-w) ⬝ᵥ M *ᵥ (c-w) / 2 := by
  intro c
  have e : M *ᵥ c = -div P := by
    rw [show c = - (M⁻¹ *ᵥ div P) from rfl,Matrix.mulVec_neg,Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ u,Matrix.one_mulVec]
  rw [gaugePart,Matrix.mulVec_sub,sub_dotProduct,dotProduct_sub,dotProduct_sub,
    dual s c w,e,dotProduct_neg,dotProduct_neg]
  ring
end Gravity.TorusPalatini
