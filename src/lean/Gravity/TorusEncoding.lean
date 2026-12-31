module
public import Gravity.TorusProduct
public import Gravity.TorusComposition

/-! Fourier encoding of a continuous field and columnwise matrix multiplication.
The range identities are in the same real Fourier coordinates at each order. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusEncoding
open TorusModes TorusGradient TorusFrame TorusContinuous TorusParseval
open TorusProduct TorusMultiplication MeasureTheory

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure volume48 :=
  inferInstanceAs (IsProbabilityMeasure (volume : Measure Torus))

abbrev Mat := Components →L[ℝ] Components
def basis (a : Component) := (Pi.basisFun ℝ Component) a

def column (a : Component) : Bilinear :=
  ContinuousLinearMap.smulRightL ℝ ℝ ℝ Components Components (ContinuousLinearMap.proj a)

theorem expand (A : Mat) (x : Components) :
    ∑ a, column a (A (basis a)) x = A x := by
  have eq := (Pi.basisFun ℝ Component).sum_repr x
  simp only [Pi.basisFun_repr] at eq
  have h := congrArg A eq
  rw [map_sum] at h
  simp only [map_smul] at h
  exact h

theorem unitExists : ∃ u : H, read 0 u =ᵐ[volume48] fun _ => basis 0 :=
  TorusSynthesis.onto (g := fun _ => basis 0) fun _ => memLp_const _

def encode : Fields →L[ℝ] H :=
  (ContinuousLinearMap.apply ℝ H unitExists.choose).comp
    (operator.comp ((column 0).compLeftContinuous ℝ Torus))

theorem encoded (f : Fields) : read 0 (encode f) =ᵐ[volume48] f := by
  filter_upwards [action ((column 0).compLeftContinuous ℝ Torus f) unitExists.choose,
    unitExists.choose_spec] with z a b
  change read 0 (encode f) z = column 0 (f z) (read 0 unitExists.choose z) at a
  rw [a,b]
  change basis 0 0 • f z = f z
  simp [basis]

theorem readSum {ι : Type} [DecidableEq ι] (k : ℕ) (s : Finset ι) (u : ι → H) :
    ∀ᵐ z ∂volume48, read k (∑ i ∈ s, u i) z = ∑ i ∈ s, read k (u i) z := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty,asZero k,map_zero]
    simpa using TorusSynthesis.scale 0 (0:H)
  | @insert i s hi ih =>
    filter_upwards [ih,readAdd k (u i) (∑ j ∈ s, u j)] with z a b
    rw [Finset.sum_insert hi,Finset.sum_insert hi,b,a]

variable {s k : ℕ}

def matrix (hs : 6 ≤ s) (hk : k ≤ s) (f : Component → H) : H →L[ℝ] H :=
  ∑ a, mul (column a) hs hk (f a)

theorem acts (hs : 6 ≤ s) (hk : k ≤ s) (f : Component → H) (A : Torus → Mat)
    (h : ∀ a, ∀ᵐ z ∂volume48, read k (f a) z = A z (basis a)) (v : H) :
    ∀ᵐ z ∂volume48, read k (matrix hs hk f v) z = A z (read s v z) := by
  rw [matrix,FunLike.coe_sum,Finset.sum_apply]
  filter_upwards [readSum k Finset.univ (fun a => mul (column a) hs hk (f a) v),
    ae_all_iff.mpr h,ae_all_iff.mpr (fun a => mulActs (column a) hs hk (f a) v)] with z e b c
  rw [e,← expand (A z)]
  exact Finset.sum_congr rfl fun a _ => by rw [c a,b a]


theorem shiftEncode (w : ScalarLocalization.Patch) (f g : Fields)
    (h : ∀ z, g z = f (z + TorusShift.displacement w)) :
    encode g = TorusTranslation.rotate w (encode f) := by
  have a : Measure.IsAddRightInvariant volume48 := by
    let _ : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
      inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
    exact inferInstanceAs (Measure.IsAddRightInvariant (volume : Measure Torus))
  apply TorusSynthesis.unique
  filter_upwards [encoded g,TorusShift.shiftRead w (encode f),
    (measurePreserving_add_right volume48 (TorusShift.displacement w)).quasiMeasurePreserving.ae
      (encoded f)] with y e b c
  exact e.trans ((h y).trans (b.trans c).symm)

theorem encodedHigher (k : ℕ) (f : Fields) (u : H) (h : read k u =ᵐ[volume48] f) :
    lower k u = encode f := by
  rw [asZero] at h
  exact TorusSynthesis.unique (h.trans (encoded f).symm)
end Gravity.TorusEncoding
