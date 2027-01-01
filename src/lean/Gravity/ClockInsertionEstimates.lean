module
public import Gravity.ClockInsertionCurves

/-! Recover the estimates used in the quadrature limit from the local
vectors at the instant of insertion, without input on the inverse flow. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockTangent
open TorusModes TorusEmbedding TorusLegendre TorusConsistency
open TorusScheme TorusTail TorusTaylor Filter Set LegendreFlow
open scoped Topology ContDiff
variable (s : ℕ) (C : Coefficients) {U : ℝ → Phase} {T : Slab} {Z : ∀ m, ℝ → Modes m}
open TorusLimit Realization SpinRealization ClockHamilton
open scoped ComplexInnerProductSpace
attribute [local instance] InnerProductSpace.rclikeToReal
variable {profile : TorusScheme.Profile} [TorusScheme.Coding profile] {m : ℕ}
variable {k : ℕ} {x y : Phase}
open TorusDynamical TorusRealization
open TorusGradient (unit unitPos)
variable {a b c K A : ℝ} {q : ℝ → Modes m} {z : ℝ → Modes k}
variable {v : ∀ m, ℝ → Modes m}
open TorusFromData (Evolution)
open TorusSpacetime (Field)
open TorusCauchy (Data)
open TorusConcrete (model)
variable {n : ℕ} {B : ℝ} {D : Data} {X : Field}
open ClockExperiment (Path)
variable {t : ℝ} {P Q : ∀ m, Modes m → Modes m} {Y W : ℝ → Phase}
open ClockExperiment (Sources finite momentum)
open ClockProbe (Channel)
open ClockCutoff (Mode ratio)
open HarmonicJets (Index)
variable {J : ∀ m, Sources s C m (Bool × Index)}

theorem finiteBack (tr : Path s C m (Z m) T) (i : Channel) (t : ℝ) :
    (finite J Z T m i).val t =
      ClockPhaseSpace.lift 0 (back s C Z T (kick s C J i) m t) ∧
    (finite J Z T m i).slope t =
      ClockPhaseSpace.lift 0 (back s C Z T (rate s C J i) m t) := by
  rw [ClockExperiment.finite,dite_eq_left tr,backEq _ _ tr,backEq _ _ tr]
  exact ⟨rfl,rfl⟩

theorem momentumBack (tr : Path s C m (Z m) T) (i : Mode × Index) (t : ℝ) :
    momentum J Z T m i t = ClockPhaseSpace.lift 0 (back s C Z T (clock s C J i) m t) := by
  rw [ClockExperiment.momentum,dite_eq_left tr,backEq _ _ tr]
  rfl


variable (h : 6 ≤ 2*n) (nz : B ≠ 0) (sol : Evolution B D T X)
  (tr : FiniteFlow (2*n) (model B h) Z T)
  (rates : Spectral (2*n) (TorusDynamical.lift B h X) Z T)
  {A₀ : ∀ m, Sources (2*n) (model B h) m (Bool × Index)}
  {Y₀ R₀ : Channel → ℝ → Phase} {G₀ : Mode × Index → ℝ → Phase}
  (loc : Local (2*n) (model B h) A₀ Z T Y₀ R₀ G₀)
include nz sol tr rates loc

theorem insertionEstimates (only : ∀ m k i, (A₀ m).C (k,true,i) = 0) :
    let C := model B h
    ∃ (y : Channel → ClockProbe.Path T) (w : Mode × Index → ClockProbe.Path T),
      ClockExperiment.Estimates A₀ Z T y ∧ ClockExperiment.Clocks A₀ Z T w ∧
      (∀ i, EqOn (y i).val (transportBack (2*n) C Z T (Y₀ i)) T.closed) ∧
      (∀ j, EqOn (w j).val (transportBack (2*n) C Z T (G₀ j)) T.closed) := by
  choose y y₀ y₁ using impulseCurve h nz sol tr rates loc
  choose w w₀ _ using momentumCurve h nz sol tr rates loc only
  let L := ClockPhaseSpace.lift 0
  refine ⟨y,w,⟨?_,?_,?_⟩,?_,y₀,w₀⟩
  · intro i t ht
    rw [y₀ i ht]
    refine (L.continuous.continuousAt.tendsto.comp
      (pullLimit h nz sol tr rates (loc.impulse i) ht)).congr' ?_
    filter_upwards [tr] with m e
    exact (finiteBack _ _ (J := A₀) e i t).1.symm
  · intro _ i t ht
    rw [y₁ i]
    refine (L.continuous.continuousAt.tendsto.comp
      (pullLimit h nz sol tr rates (loc.derivative i) ht)).congr' ?_
    filter_upwards [tr] with m e
    exact (finiteBack _ _ (J := A₀) e i t).2.symm
  · obtain ⟨M,bound⟩ := boundedBack h nz sol tr rates loc
    refine ⟨‖L‖*M,?_⟩
    filter_upwards [tr,bound] with m e b i t ht
    obtain ⟨u,v⟩ := finiteBack _ _ (J := A₀) e i t
    rw [u,v,mul_assoc]
    exact ⟨(L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (b i t ht).1 (norm_nonneg _)),
      fun _ => (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (b i t ht).2 (norm_nonneg _))⟩
  · intro i t ht
    rw [w₀ i ht]
    refine (L.continuous.continuousAt.tendsto.comp
      (pullLimit h nz sol tr rates (loc.vertical i) ht)).congr' ?_
    filter_upwards [tr] with m e
    exact (momentumBack _ _ (J := A₀) e i t).symm
end Gravity.ClockTangent
