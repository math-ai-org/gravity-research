module
public import Gravity.ClockSourceAdjoint
public import Gravity.ClockProbeDerivative

/-! The Fréchet differential of a smeared local density on the physical
jet. All derivatives of the density are taken before smearing. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockSource
open TorusModes TorusParseval TorusFrame TorusContinuous UnitAddTorus
open ClockProbe (probe)
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff ComplexConjugate
variable {s n : ℕ} {T : Slab} {t : ℝ}
open TorusGradient (gradient)
open TorusGraph (Slot lift)
open TorusTail (smoother)
open ClockLocal (Jet jet)
open TorusCoefficients (average)
open TorusComposition (compose)
variable (h : 6 ≤ s) {F : Jet → ℝ} {x : Phase}

def reading (k : K) (F : Jet → ℝ) (x : Phase) :=
  average (ClockLocal.profile k * compose F (jet h x))

def entry (A : Jet →L[ℝ] ℝ) (i : Outer) (a : Slot) (j : Component) :=
  A (Pi.single i (Pi.single a (Pi.single j 1)))

theorem expand (A : Jet →L[ℝ] ℝ) (u : Jet) :
    A u = ∑ i, ∑ a, ∑ j, entry A i a j * u i a j := by
  let e := fun i a j => (Pi.single i (Pi.single a (Pi.single j 1)) : Jet)
  have eq : ∑ i, ∑ a, ∑ j, u i a j • e i a j = u := by
    funext i a j
    simp only [e,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply,ite_apply,
      Pi.zero_apply,mul_ite,mul_zero,mul_one]
    simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true,Finset.sum_ite_irrel,
      Finset.sum_const_zero]
  calc
    _ = A (∑ i, ∑ a, ∑ j, u i a j • e i a j) := congrArg A eq.symm
    _ = _ := by simp only [map_sum,map_smul,smul_eq_mul,mul_comm,entry,e]

def row (F : Jet → ℝ) (x : Phase) (z : Torus) := fderiv ℝ F (jet h x z)

theorem derivative (d : ∀ z, ContDiffAt ℝ ∞ F (jet h x z)) (k : K) (u : Phase) :
    fderiv ℝ (reading h k F) x u =
      ∫ z, probe k z * row h F x z (jet h u z) ∂volume48 := by
  have e := (TorusComposition.derivative (fun z => (d z).of_le (by simp))).comp x (jet h).hasFDerivAt
  have m := average.hasFDerivAt.comp x (e.const_mul (ClockLocal.profile k))
  unfold reading
  rw [show fderiv ℝ (fun y => average (ClockLocal.profile k * compose F (jet h y))) x = _
    from m.fderiv]
  apply integral_congr_ae
  filter_upwards with z
  change probe k z * (compose (fderiv ℝ F) (jet h x) z) (jet h u z) = _
  rw [TorusComposition.value (fun a => (d a).continuousAt_fderiv (by simp))]
  rfl

theorem readJet (w : Phase) (i : Outer) (a : Slot) :
    ∀ᵐ z ∂volume48, read 0 (jetSlot s w i a) z = jet h w z i a := by
  have e : lift w a = TorusLocal.extract a (ClockLocal.args w) := by
    rcases a with (_|_|i) <;> rfl
  cases i with
  | none =>
    change ∀ᵐ z ∂volume48, read 0 (lower s (lift w a)) z = _
    rw [TorusProduct.readLower,zero_add,e]
    exact (TorusLocal.sampleValue (TorusCoefficients.order h) (ClockLocal.args w) a).mono fun _ e => e.symm
  | some i =>
    change ∀ᵐ z ∂volume48, read 0 (lower (s-1) (gradient i (lift w a))) z = _
    rw [TorusProduct.readLower,zero_add,e]
    exact (TorusContinuous.represents (show 3 ≤ s-1 by omega) (gradient i (TorusLocal.extract a (ClockLocal.args w)))).mono fun _ u => u.symm

def Represents (p : ℕ) (x : Phase) (k : K) (F : Jet → ℝ) (A : Cojet) :=
  ∀ i a, ∀ᵐ z ∂volume48, ∀ j, read 0 (lower (p+2) (A i a)) z j =
    probe k z * entry (row h F x z) i a j

theorem pairing {A : Cojet} {k : K} {p : ℕ} (d : ∀ z, ContDiffAt ℝ ∞ F (jet h x z))
    (r : Represents h p x k F A) (w : Phase) :
    symplectic 0 (smoother p (combine A)) (smoother s w) = fderiv ℝ (reading h k F) x w := by
  rw [combineApply,adjoint p (show 1 ≤ s by omega),derivative h d]
  let f := fun i a z => ∑ j, read 0 (lower (p+2) (A i a)) z j *
    read 0 (jetSlot s w i a) z j
  have ok (i : Outer) (a : Slot) : Integrable (f i a) volume48 := (TorusSynthesis.inner _ _).1
  have eq (i : Outer) (a : Slot) :
      ⟪lower (p+2) (A i a),jetSlot s w i a⟫ = ∫ z, f i a z ∂volume48 :=
    (TorusSynthesis.inner _ _).2
  simp_rw [eq]
  have a (i : Outer) : Integrable (fun z => ∑ j, f i j z) volume48 :=
    integrable_finsetSum _ fun j _ => ok i j
  have b (i : Outer) : (∑ j, ∫ z, f i j z ∂volume48) = ∫ z, ∑ j, f i j z ∂volume48 :=
    (integral_finsetSum _ fun j _ => ok i j).symm
  simp_rw [b]
  rw [← integral_finsetSum _ (fun i _ => a i)]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (r i)),
    ae_all_iff.mpr (fun i => ae_all_iff.mpr (readJet h w i))] with z l u
  rw [expand]
  simp only [f,l,u,Finset.mul_sum,mul_assoc]
end Gravity.ClockSource
