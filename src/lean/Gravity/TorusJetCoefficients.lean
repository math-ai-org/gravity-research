module
public import Gravity.TorusEnvelope

/-! Source and flux coefficients of the metric variation in the
densitized inverse coordinates. No field equation enters here. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusJetCoefficients
open HarmonicJets (Index Vec Two)
open TorusCoordinates (Mat)
open TorusConnection TorusPalatini TorusJetDensity TorusCurrent TorusLocal
open scoped Matrix.Norms.Operator
open scoped Matrix ContDiff

def pairing (f : Two) : Mat →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (𝕜 := ℝ)
    { toFun := fun M => pair M f
      map_add' := fun M N => by simp [pair,add_mul,Finset.sum_add_distrib]
      map_smul' := fun a M => by simp [pair,Finset.mul_sum,mul_assoc] }

def source (B : ℝ) (C : Tensor) (c w : Vec) (i j : Index) :=
  B * (-(C i * C j).trace + (∑ a, C i a j * (C a).trace) + c i * c j / 2) - w i * w j / 2

def flux (B : ℝ) (C : Tensor) (c : Vec) (k i j : Index) :=
  B * (-C i k j + if k = j then (C i).trace + c i else 0)

def position (B : ℝ) (x : Point) := source B (connection x) (gauge x) (gradient x)
def momentum (B : ℝ) (x : Point) := flux B (connection x) (gauge x)

theorem tracePart (P : Tensor) (c : Vec) :
    (∑ k, ∑ i, ∑ j, P k i j * (if k = j then c i else 0)) = ∑ i, div P i * c i := by
  simp only [mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [Finset.sum_comm]
  simp only [div,Finset.sum_mul]

theorem spatial (B : ℝ) (P C : Tensor) (c : Vec) :
    (∑ k, pairing (flux B C c k) (P k)) =
      B * (-boundary P C + c ⬝ᵥ div P) := by
  have p (k i j : Index) : P k i j * flux B C c k i j =
      B * (-(P k i j * C i k j) + P k i j * (if k = j then (C i).trace + c i else 0)) := by
    rw [flux]; ring
  change (∑ k, pair (P k) (flux B C c k)) = _
  simp only [pair,p,← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_neg_distrib]
  rw [tracePart P (fun i => (C i).trace + c i),dotProduct_comm]
  simp only [boundary,link,pair,dotProduct,mul_add,Finset.sum_add_distrib]
  ring

theorem temporal (B : ℝ) (M : Mat) (C : Tensor) (c w : Vec) :
    pairing (source B C c w) M =
      B * (-quad M C C + c ⬝ᵥ M *ᵥ c / 2) - w ⬝ᵥ M *ᵥ w / 2 := by
  change pair M _ = _
  simp only [quad,TorusPalatini.first,second,pair,dotProduct,Matrix.mulVec,
    Finset.mul_sum,Finset.sum_div,← Finset.sum_sub_distrib,← Finset.sum_add_distrib,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  dsimp only [source]
  rw [← Finset.mul_sum]
  ring

def linear (B : ℝ) (C : Tensor) (c w : Vec) (x : Point) :=
  pairing (source B C c w) (metricDensity x) + ∑ k, pairing (flux B C c k) (rate x k)

theorem value (B : ℝ) (C : Tensor) (c : Vec) (x : Point) :
    frozen B C c x = linear B C c (gradient x) x := by
  rw [linear,temporal,spatial,frozen,connectionPart,gaugePart]
  ring

end Gravity.TorusJetCoefficients
