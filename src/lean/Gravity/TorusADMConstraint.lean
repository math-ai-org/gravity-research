module
public import Gravity.TorusCanonical

noncomputable section
@[expose] public section
namespace Gravity.TorusADMConstraint
open TorusCauchy TorusSliceDiff TorusInduced
open TorusADM (Spatial normal Shift)
open TorusParseval (Torus)
open HarmonicJets (Index)
open scoped Matrix.Norms.Operator
open scoped Matrix

open TorusGauss TorusGaussTrace TorusSliceMatter
open TorusCanonical (H Hi lowered)
variable {B κ : ℝ} (b : 2 * B * κ = 1) {D : Data}
variable (a : Regular D) (z : Torus) (s : Skew D z)
include b a s

theorem hamiltonian :
    H B D z = 2 * B * volume D z *
      (alongNormal D z (projected D z) - κ * alongNormal D z (source D z)) := by
  have p := positive D z
  have n : B ≠ 0 := by intro e; rw [e] at b; simp at b
  have t : D.π z = volume D z * TorusSliceMatter.velocity D z :=
    (mul_div_cancel₀ _ p.ne').symm
  rw [H,TorusCanonical.kinetic B D z n,t]
  have v : (volume D z * TorusSliceMatter.velocity D z)^2 / (2 * volume D z) =
      volume D z / 2 * TorusSliceMatter.velocity D z ^ 2 := by field_simp
  rw [v]
  linear_combination volume D z * B * TorusGaussTrace.energy z a s -
    volume D z / 2 * TorusSliceMatter.energy D z +
    volume D z * alongNormal D z (source D z) * b

theorem momentum (j : Fin 3) :
    Hi B D z j = 2 * B * volume D z * D.N z *
      (projected D z j.succ - κ * source D z j.succ) := by
  have t : D.π z = volume D z * TorusSliceMatter.velocity D z :=
    (mul_div_cancel₀ _ (positive D z).ne').symm
  rw [Hi,TorusCanonical.sumDerivative B z a,t]
  linear_combination 2 * B * volume D z * TorusGaussTrace.momentum z a s j -
    volume D z * TorusSliceMatter.momentum D z j +
    volume D z * D.N z * source D z j.succ * b

theorem point :
    (H B D z = 0 ∧ ∀ j, Hi B D z j = 0) ↔
    TorusSpatialConstraint.constraints κ (metric D z)⁻¹ (curvature D z) (gradient D z) := by
  have p := positive D z
  have l := D.lapse z
  have n : B ≠ 0 := by intro e; rw [e] at b; simp at b
  have u : 2 * B * volume D z ≠ 0 := by positivity
  have v : 2 * B * volume D z * D.N z ≠ 0 := by positivity
  change _ ↔ ∀ i, projected D z i = κ * source D z i
  simp only [hamiltonian b a z s,momentum b a z s,mul_eq_zero,u,v,false_or,sub_eq_zero]
  have e (w : ∀ i : Fin 3, projected D z i.succ = κ * source D z i.succ) :
      alongNormal D z (projected D z) = κ * alongNormal D z (source D z) ↔
      projected D z 0 = κ * source D z 0 := by
    simp only [alongNormal,w,mul_left_comm (D.β z _) κ,← Finset.mul_sum,mul_sub,
      sub_left_inj]
  constructor
  · rintro ⟨h,w⟩ i
    cases i using Fin.cases with
    | zero => exact (e w).mp h
    | succ j => exact w j
  intro h
  exact ⟨(e (fun i => h i.succ)).mpr (h 0),fun i => h i.succ⟩

omit a s in
theorem equivalence {X : TorusSpacetime.Field} {I : Set ℝ}
    (r : TorusInitialSlice.Starts D X) (h : TorusBianchi.Region I X) (t : (0:ℝ) ∈ I) :
    TorusCanonical.constraints B D ↔ TorusCauchy.constraints D κ :=
  forall_congr' fun y => point b (regular r h t) y (skew y r h t)

end Gravity.TorusADMConstraint
