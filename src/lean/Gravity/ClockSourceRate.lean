module
public import Gravity.ClockPhysicalSource

/-! The same H⁴ weight controls every fixed time derivative. All
constants are taken on the unfiltered compact orbit. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockSource
open TorusModes TorusParseval TorusFrame TorusContinuous UnitAddTorus
open ClockProbe (probe)
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff ComplexConjugate
variable {s n : ℕ} {T : Slab} {t : ℝ}
open TorusGradient (gradient)
open TorusGraph (Slot)
open TorusTail (smoother)
open ClockLocal (Jet jet)
open TorusCoefficients (average)
open TorusComposition (compose)
variable (h : 6 ≤ s) {F : Jet → ℝ} {x : Phase}
open TorusMultiplication (MatrixField operator action)
open TorusRegularPath (Smooth orbit)
open TorusShift (displacement)
open TorusTranslation (rotate)
open TorusEncoding (column)
open TorusBessel (lifted)
open SpatialEnergy (Op)
open ScalarLocalization (Patch)
variable {I : Set ℝ} {U : ℝ → Phase}
open TorusDynamical (lift)
open TorusSpacetime (Field)
open TorusCauchy (Data)
open TorusFromData (Evolution)
open HarmonicJets (Index)
open TorusCoefficients (order)
variable {B : ℝ} {D : Data} {X : TorusSpacetime.Field}

def family (p d : ℕ) (U : ℝ → Phase) (F : Jet → ℝ) :=
  deriv^[d] (fun t => transfer h p F (U t))

def rate (p d : ℕ) (U : ℝ → Phase) (F : Jet → ℝ) (k : K) (t : ℝ) :=
  family h p d U F t (mode (2*p+2) k)

theorem smoothRate (bg : Background h I U F) (ht : t ∈ I) (p d : ℕ) :
    ContDiffAt ℝ ∞ (family h p d U F) t := by
  induction d with
  | zero => exact smoothTransfer h bg ht p
  | succ d ih =>
    rw [family,Function.iterate_succ_apply']
    exact ih.derivWithin (by simp)

theorem next (bg : Background h I U F) (ht : t ∈ I) (p d : ℕ) (k : K) :
    HasDerivAt (rate h p d U F k) (rate h p (d+1) U F k t) t := by
  have eq : family h p (d+1) U F = deriv (family h p d U F) :=
    Function.iterate_succ_apply' _ _ _
  unfold rate
  rw [eq]
  simpa only [map_zero,add_zero] using!
    ((smoothRate h bg ht p d).differentiableAt (by simp)).hasDerivAt.clm_apply
      (hasDerivAt_const t (mode (2*p+2) k))

theorem uniform (bg : Background h T.closed U F) (p d : ℕ) :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ k t, t ∈ T.closed →
      ‖rate h p d U F k t‖ ≤ K₀ * ‖mode (2*p+2) k‖ := by
  have c : ContinuousOn (family h p d U F) T.closed := fun t ht =>
    (smoothRate h bg ht p d).continuousAt.continuousWithinAt
  obtain ⟨M,m⟩ := isCompact_Icc.exists_bound_of_continuousOn c
  refine ⟨max M 0,le_max_right _ _,fun k t ht => ?_⟩
  exact (family h p d U F t).le_of_opNorm_le ((m t ht).trans (le_max_left _ _)) _

theorem physicalBounds (nz : B ≠ 0) (sol : Evolution B D T X) (d : ℕ) :
    let U := lift B h X
    ∃ L : ℝ, 0 ≤ L ∧ ∀ i k t, t ∈ T.closed →
      ‖rate h 1 d U (adm B i) k t‖ ≤ L * ClockCutoff.ratio k ∧
      ‖rate h 1 d U (gauge B i) k t‖ ≤ L * ClockCutoff.ratio k := by
  intro W
  choose A a u using fun i => uniform h (admBackground h nz sol i) 1 d
  choose M b v using fun i => uniform h (gaugeBackground h sol i) 1 d
  refine ⟨∑ i, (A i + M i),Finset.sum_nonneg (fun i _ => add_nonneg (a i) (b i)),?_⟩
  intro i k t ht
  have l := Finset.single_le_sum (f := fun i => A i + M i)
    (fun j _ => add_nonneg (a j) (b j)) (Finset.mem_univ i)
  rw [← size]
  exact ⟨(u i k t ht).trans (mul_le_mul_of_nonneg_right
    ((le_add_of_nonneg_right (b i)).trans l) (norm_nonneg _)),
    (v i k t ht).trans (mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_left (a i)).trans l) (norm_nonneg _))⟩
end Gravity.ClockSource
