module
public import Gravity.TorusJetDensity

/-! Regularity of the coordinate connection and contracted gauge
covector as functions of the first jet. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusJetSmooth
open HarmonicJets (Index Vec)
open TorusCoordinates (Mat)
open TorusDensitized TorusConnection TorusJetDensity TorusLocal
open scoped Matrix.Norms.Operator
open scoped Matrix ContDiff

def lowerMap (i : Index) : Tensor →L[ℝ] Mat :=
  LinearMap.toContinuousLinearMap (𝕜 := ℝ)
    { toFun := fun A => lower A i
      map_add' := by
        intro x y
        ext j k
        simp only [lower,Matrix.of_apply,Matrix.add_apply,Pi.add_apply]
        ring
      map_smul' := by
        intro a x
        ext j k
        simp only [lower,Matrix.of_apply,Matrix.smul_apply,Pi.smul_apply,RingHom.id_apply,smul_eq_mul]
        ring }

def divergence : Tensor →L[ℝ] Vec :=
  LinearMap.toContinuousLinearMap (𝕜 := ℝ)
    { toFun := div
      map_add' := fun x y => by funext i; simp [div,Finset.sum_add_distrib]
      map_smul' := fun a x => by funext i; simp [div,Finset.mul_sum] }

theorem field : ContDiff ℝ ∞ base := by
  change ContDiff ℝ ∞ (fun x : Point => TorusBasis.flat + unpack (x (some none)))
  fun_prop

theorem spatial : ContDiff ℝ ∞ tangent := by
  unfold tangent
  fun_prop

variable {x : Point} (d : good x)
include d

theorem metric : ContDiffAt ℝ ∞ metricDensity x :=
  (smooth (regular d)).comp _ field.contDiffAt

theorem jet : ContDiffAt ℝ ∞ rate x := by
  have h := ((smooth (regular d)).fderiv_right (m := ∞) (by simp)).comp x field.contDiffAt
  apply contDiffAt_pi.mpr
  intro i
  exact h.clm_apply (contDiffAt_pi.mp spatial.contDiffAt i)

theorem christoffel : ContDiffAt ℝ ∞ connection x := by
  have h := (smoothInv (unit (regular d))).comp x field.contDiffAt
  apply contDiffAt_pi.mpr
  intro i
  exact h.mul ((lowerMap i).contDiff.comp spatial).contDiffAt

theorem vector : ContDiffAt ℝ ∞ gauge x := by
  have u : IsUnit (metricDensity x).det := unit ((det (regular d)).trans_lt (regular d))
  have h := (smoothInv u).comp x (metric d)
  have v := divergence.contDiff.contDiffAt.comp x (jet d)
  apply contDiffAt_pi.mpr
  intro i
  change ContDiffAt ℝ ∞ (fun y => -(∑ j, entry i j ((metricDensity y)⁻¹) *
    divergence (rate y) j)) x
  have m (j : Index) : ContDiffAt ℝ ∞ (fun y => entry i j ((metricDensity y)⁻¹)) x :=
    (entry i j).contDiff.contDiffAt.comp _ h
  have p (j : Index) : ContDiffAt ℝ ∞ (fun y => divergence (rate y) j) x :=
    contDiffAt_pi.mp v j
  fun_prop

end Gravity.TorusJetSmooth
