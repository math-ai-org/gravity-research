module
public import Gravity.ClockStaticVariation
public import Gravity.ClockTestBall
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! Project a summably weighted Fourier basis onto the closed span of
the tests supported in U. The heavier norm here serves only to control
each fixed smooth test up to a constant. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockStatic
open Filter Set Topology
open TorusModes TorusParseval
open TorusRegularPath (Smooth)
open ClockCutoff (ratio)
open scoped ContDiff
variable (U : Set Torus)

def localTests : Set H := {u | Smooth instant.closed (fun _ => u) ∧ tsupport (scalar u) ⊆ U}

def space := (Submodule.span ℝ (localTests U)).topologicalClosure

instance : (space U).HasOrthogonalProjection := by
  let k : IsClosed (space U : Set H) := Submodule.isClosed_topologicalClosure _
  let z : CompleteSpace ↥(space U) := inferInstance
  infer_instance

def project := (space U).starProjection

def direction (j : Label) := project U (lower 6 (TorusEquation.basis j))

theorem dirBound (j : Label) : ‖direction U j‖ ≤ (factor 6 j)⁻¹ := by
  apply ((space U).starProjection.le_of_opNorm_le (space U).starProjection_norm_le _).trans
  rw [one_mul,lower,TorusEquation.mulBasis,norm_smul,TorusEquation.basis,lp.norm_single
    (by norm_num),norm_one,mul_one,Real.norm_of_nonneg (inv_nonneg.mpr (pos _ _).le)]

theorem majorize (j : Label) : ‖direction U j‖ ≤ ratio j.1 := by
  apply (dirBound U j).trans
  exact (one_div _).symm.le.trans (div_le_div_of_nonneg_right (oneFactor 4 j)
    (pos 6 j).le)

theorem decay : Summable (fun j => ‖direction U j‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (dirBound U)
  refine (summable_prod_of_nonneg (fun j => inv_nonneg.mpr (pos _ _).le)).mpr
    ⟨fun _ => (hasSum_fintype _).summable,?_⟩
  have b : Summable (fun k : K => (factor 6 (k,0))⁻¹) := by
    refine Summable.of_nonneg_of_le (fun _ => inv_nonneg.mpr (pos _ _).le) ?_
      (TorusSummability.three.mul_left (TorusSummability.constant^6))
    intro k
    convert TorusSummability.majorant (s := 3) (by decide) k 0 using 1
    simp only [factor,← inv_pow,← pow_mul]
  simpa [tsum_fintype,factor,weight,frequency,wave] using b.mul_left (Fintype.card Component : ℝ)

def compactTests : Set H := range (ClockBall.series (direction U))

theorem compact : IsCompact (compactTests U) :=
  isCompact_range (ClockBall.cont _ (decay U))

theorem fixes {u : H} (a : u ∈ localTests U) : project U u = u :=
  Submodule.starProjection_eq_self_iff.mpr (subset_closure (Submodule.subset_span a))

theorem extend {f : H →L[ℝ] ℝ} (a : ∀ v ∈ localTests U, f v = 0) (w : H) :
    f (project U w) = 0 := by
  have i : space U ≤ f.ker :=
    Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr fun _ hv => a _ hv)
      f.isClosed_ker
  exact i ((space U).starProjection_apply_mem w)

theorem unitCoefficients {v : H} (a : ‖v‖ ≤ 1) : (fun i => v i) ∈ ClockBall.ball Label := by
  intro s
  have k := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) v s
  have l : ‖v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v]
  norm_num [Real.norm_eq_abs,sq_abs] at k
  exact k.trans l

theorem expansion (v : H) :
    HasSum (fun j => v j • direction U j) (project U (lower 6 v)) := by
  have a := ((lp.hasSum_single (p := 2) (by simp) v).mapL (lower 6)).mapL (project U)
  convert a using 1
  ext j : 1
  have b : v j • TorusEquation.basis j = lp.single 2 j (v j) := by
    rw [TorusEquation.basis,← lp.single_smul,smul_eq_mul,mul_one]
  rw [direction,← map_smul,← map_smul,b]

theorem covers {u : H} (a : u ∈ localTests U) :
    ∃ c : ℝ, 0 < c ∧ c • u ∈ compactTests U := by
  let v := TorusRegularPath.lift 6 (fun _ => u) 0
  let c := (1 + ‖v‖)⁻¹
  have p : 0 < 1 + ‖v‖ := by positivity
  have b : ‖c • v‖ ≤ 1 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr p.le),inv_mul_le_iff₀ p]
    linarith
  refine ⟨c,inv_pos.mpr p,⟨fun i => (c • v : H) i,unitCoefficients b⟩,?_⟩
  have r : lower 6 v = u := TorusRegularPath.recover a.1 instant.zero 6
  exact (expansion U (c • v)).tsum_eq.trans (by rw [map_smul,r,map_smul,fixes U a])

end Gravity.ClockStatic
