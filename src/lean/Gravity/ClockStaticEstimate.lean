module
public import Gravity.ClockStaticVariation

/-! The error in an equal-time Hamiltonian vector is bounded by a
vanishing multiple of the H⁴ norm of its test. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockStatic
open Filter Set Topology MeasureTheory
open TorusModes TorusParseval TorusFrame TorusContinuous
open ClockLocal (Jet jet)
open TorusCoefficients (average)
open TorusTail (smoother)
open TorusGraph (Slot)
open TorusRegularPath (Smooth)
open ClockSource
open scoped RealInnerProductSpace ContDiff
variable {s : ℕ} (h : 6 ≤ s) {F : Jet → ℝ} {x : Phase}
open TorusEmbedding (embed project)
open TorusScheme (filtered)
open ClockApprox (Fast fieldOf response pull ScalarField)
open TorusConsistency (cost)

def smear : H →L[ℝ] ScalarField →L[ℝ] ℝ :=
  (ContinuousLinearMap.compL ℝ ScalarField ScalarField ℝ average).comp
    ((ContinuousLinearMap.mul ℝ ScalarField).comp scalar)

theorem gradient {y : Phase} (d : ∀ z, ContDiffAt ℝ ∞ F (jet h y z)) (v : H) :
    fderiv ℝ (energy h F v) y = (smear v).comp (response h F y) :=
  ((smear v).hasFDerivAt.comp y
    (((ClockApprox.regular h d).1.differentiableAt (by simp)).hasFDerivAt)).fderiv

def kick (F : Jet → ℝ) (x : Phase) (m : ℕ) (v : H) :=
  pull s m ((smear v).comp (response h F (TorusModes.filter m x)))

theorem fast (sm : SmoothData x) :
    Fast instant (fun m _ => TorusModes.filter m x) (fun _ => x) := by
  have a : Fast instant (fun _ _ => x) (fun _ => x) :=
    fun _ _ => ⟨0,le_rfl,Eventually.of_forall fun _ _ _ => by simp⟩
  exact a.filter (TorusRegularPath.bounded sm.1 sm.2)

theorem mainTerm (sm : SmoothData x) (r : Regular h x F) (m : ℕ) (v : H) :
    embed 0 m (pull s m ((smear v).comp (response h F x))) =
      TorusModes.filter m (impulse h F x v) := by
  rw [← gradient h r.self_of_nhds,← ClockApprox.dropOrder 2]
  have a (w : Phase) : symplectic 0 (smoother 2 (transfer h 1 F x v)) (smoother s w) =
      fderiv ℝ (energy h F v) x w := generates h sm r v w
  rw [ClockApprox.representLow a,ClockApprox.commute]
  rfl

theorem scalarBound (v : H) : ‖smear v‖ ≤ ‖average‖ * ‖scalar‖ * ‖v‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  change ‖average (scalar v * u)‖ ≤ _
  apply (average.le_opNorm _).trans
  rw [mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [← mul_assoc]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (scalar.le_opNorm _) (norm_nonneg _))

theorem estimate (sm : SmoothData x) (r : Regular h x F) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m in atTop, ∀ v : H, ‖embed 0 m (kick h F x m v) -
      TorusModes.filter m (impulse h F x v)‖ ≤ ε * ‖v‖ := by
  have b := (fast sm).smooth (f := response h F) continuousOn_const
    (fun _ _ => (ClockApprox.regular h r.self_of_nhds).2.of_le (by simp))
  filter_upwards [b.priced (s+1) (‖average‖ * ‖scalar‖) (by positivity) he] with m hm v
  have q := hm 0 instant.zero
  let R := response h F (TorusModes.filter m x) - response h F x
  rw [kick,← mainTerm h sm r,← map_sub,← map_sub,← ContinuousLinearMap.comp_sub]
  refine (ClockApprox.costBound _ _ _ _).trans ?_
  have a := ((smear v).opNorm_comp_le R).trans
    (mul_le_mul_of_nonneg_right (scalarBound v) (norm_nonneg _))
  apply (mul_le_mul_of_nonneg_left a
    (mul_nonneg (TorusConsistency.costPos _ _) (TorusConsistency.costPos _ _))).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right q (norm_nonneg v))
  change cost 0 m * cost s m * _ ≤ cost (s+1) m * (‖average‖ * ‖scalar‖) * ‖R‖ * _
  unfold cost
  rw [← pow_add,show 0+1+(s+1) = s+1+1 by omega]
  exact le_of_eq (by ring)

end Gravity.ClockStatic
