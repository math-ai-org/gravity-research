module
public import Gravity.ClockOrbitRates
public import Gravity.ClockSourceRate

/-! Separate the probe from the differentiated density before estimating
the cutoff error. The probe contributes the H⁴/H⁶ weight only once. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockApprox
open TorusModes TorusEmbedding TorusLegendre TorusConsistency
open TorusScheme TorusTail Filter Set LegendreFlow
open scoped Topology ContDiff
variable {T : Slab} {t : ℝ}
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {X : ℕ → ℝ → E} {Y : ℕ → ℝ → F} {x : ℝ → E} {y : ℝ → F}
open ClockHamilton Realization SpinRealization TorusLimit
open scoped ComplexInnerProductSpace
attribute [local instance] InnerProductSpace.rclikeToReal
variable {s m r : ℕ} {C : Coefficients} {Z : ∀ m, ℝ → Modes m}
  {U V W : ℝ → Phase} {profile : TorusScheme.Profile} [TorusScheme.Coding profile]
open TorusDynamical (FiniteFlow)
open TorusRealization (Spectral)
variable [NormedSpace ℝ E] [NormedSpace ℝ F]
open TorusDynamical (lift)
open TorusSpacetime (Field)
open TorusCauchy (Data)
open TorusFromData (Evolution)
open TorusConcrete (model)
variable {B : ℝ} {D : Data} {R : Field}
open TorusParseval (K volume48)
open TorusParseval (Torus)
open TorusContinuous (realize)
open TorusCoefficients (average)
open ClockLocal (Jet jet)
open ClockSource (reading Background mode)
open ClockCutoff (ratio)
open MeasureTheory
variable (h : 6 ≤ s) {f : Jet → ℝ} {k : K}

abbrev ScalarField := C(Torus,ℝ)
abbrev Response := Phase →L[ℝ] ScalarField

def fieldOf (f : Jet → ℝ) (x : Phase) := TorusComposition.compose f (jet h x)

def response (f : Jet → ℝ) := fderiv ℝ (fieldOf h f)

theorem regular {x : Phase} (reg : ∀ z, ContDiffAt ℝ ∞ f (jet h x z)) :
    ContDiffAt ℝ ∞ (fieldOf h f) x ∧ ContDiffAt ℝ ∞ (response h f) x := by
  have d : ContDiffAt ℝ ∞ (fieldOf h f) x :=
    (TorusComposition.smooth reg).comp x (jet h).contDiff.contDiffAt
  exact ⟨d,d.fderiv_right (by simp)⟩

def smear (k : K) : ScalarField →L[ℝ] ℝ :=
  average.comp (ContinuousLinearMap.mul ℝ ScalarField (ClockLocal.profile k))

def test (k : K) : Response →L[ℝ] Cotangent :=
  ContinuousLinearMap.compL ℝ Phase ScalarField ℝ (smear k)

theorem differential {x : Phase} (reg : ∀ z, ContDiffAt ℝ ∞ f (jet h x z)) (k : K) :
    fderiv ℝ (reading h k f) x = test k (response h f x) :=
  ((smear k).hasFDerivAt.comp x
    (((regular h reg).1.differentiableAt (by simp)).hasFDerivAt)).fderiv

theorem weight (k : K) : 0 ≤ ratio k := by rw [← ClockSource.size]; exact norm_nonneg _

def scale := ‖average‖ * ‖realize (by decide : 3 ≤ 4)‖

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

theorem size (k : K) (x : Response) : ‖test k x‖ ≤ scale * ratio k * ‖x‖ := by
  have eq : ∀ᵐ z ∂volume48, ClockLocal.profile k z = realize (by decide : 3 ≤ 4) (mode 4 k) z 0 := by
    filter_upwards [TorusContinuous.readRealization (by decide : 3 ≤ 4) (mode 4 k),
      ClockSource.realized 4 k] with z a b
    rw [a,b,ite_eq_left rfl]
    rfl
  have e : (ClockLocal.profile k : Torus → ℝ) =ᵐ[volume] (fun z => realize (by decide : 3 ≤ 4) (mode 4 k) z 0) := eq
  have all := Measure.eq_of_ae_eq e (ClockLocal.profile k).continuous
    (show Continuous (fun z => realize (by decide : 3 ≤ 4) (mode 4 k) z 0) by fun_prop)
  let L := realize (by decide : 3 ≤ 4)
  have b : ‖ClockLocal.profile k‖ ≤ ‖L‖ * ratio k := by
    apply (ContinuousMap.norm_le (ClockLocal.profile k) (mul_nonneg (norm_nonneg L) (weight k))).mpr
    intro z
    rw [congrFun all z,← ClockSource.size]
    exact (norm_le_pi_norm (L (mode 4 k) z) 0).trans
      (((L (mode 4 k)).norm_coe_le_norm z).trans (L.le_opNorm _))
  refine ((smear k).opNorm_comp_le x).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by unfold scale; positivity) (weight k))
  intro u
  change ‖average (ClockLocal.profile k * u)‖ ≤ _
  refine (average.le_opNorm _).trans ?_
  unfold scale
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right b (norm_nonneg _))) (norm_nonneg _)
end Gravity.ClockApprox
