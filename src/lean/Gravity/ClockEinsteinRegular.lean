module
public import Gravity.ClockEinsteinTrajectory

/-! Continuity of the momentum rate follows from smooth spacetime
data, with the spatial derivative of the shift retained. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockRecursion.Space
open ClockKinetic Filter Topology Set MeasureTheory
open scoped ContDiff Matrix Matrix.Norms.Operator
open Potential
open Jet (smooth Triple Quad)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {π : E →L[ℝ] Site} {J : Prolongation E} {F : Potential.Normal.Polynomial}
  {H : E → X → ℝ} {Ω : Set E} {W : Set (E × X)}
  {O : Set Patch} {t : ℝ} {x : Patch}

namespace History
variable {Z : History E} (a : Z.Solution π J H W O t) (hx : x ∈ O)

namespace Solution
include a hx

theorem shearRegular : ContDiffAt ℝ ∞ (Z.shear t) x := by
  apply GraphCoordinates.matrix
  intro i j
  have k : smooth (fun y => Z.shift t y i) :=
    (EuclideanSpace.proj i : Patch →L[ℝ] ℝ).contDiff.comp a.shift
  simp only [shear,Matrix.of_apply,div_eq_mul_inv]
  exact (Jet.pd k j).contDiffAt.mul (a.lapse.contDiffAt.inv (a.positive x hx).ne')

theorem normalRegular : ContinuousAt (Z.normal t) x :=
  (a.lapse.continuous.continuousAt.inv₀ (a.positive x hx).ne').smul
    (continuousAt_const.prodMk_nhds a.shift.continuous.continuousAt.neg)

theorem rateRegular : ContinuousAt (Z.rate Z.covector t) x := by
  have c : ContinuousAt (fun y => (t,y)) x := continuousAt_const.prodMk_nhds continuousAt_id
  exact (((a.momenta x hx).continuousAt_fderiv (by simp)).comp
    (f := fun y => (t,y)) c).clm_apply (a.normalRegular hx)

omit a hx in
theorem smoothPair (w : X) : Continuous (fun y : Mat × X × X =>
    Observer.pairing y.1 y.2.1 y.2.2 w) := by
  have c : Continuous (fun y : Mat × X × X =>
      Observer.densityMap y.2.2 + y.1 * Observer.densityMap y.2.1 +
      Observer.densityMap y.2.1 * y.1ᵀ - traceLinear y.1 • Observer.densityMap y.2.1) := by
    have u : Continuous (fun y : Mat × X × X => y.1ᵀ) :=
      continuous_fst.matrix_transpose
    fun_prop
  have h := traceLinear.continuous.comp (c.mul (continuous_const (y := curvature w)))
  exact (continuous_const.mul h).add (show Continuous (fun y : Mat × X × X =>
    (y.2.2 6 - traceLinear y.1 * y.2.1 6) * w 6) from by fun_prop)

theorem pairingRegular (w : X) :
    ContinuousAt (fun y => Z.ratePair t y w) x := by
  have c : ContinuousAt (fun y => Z.covector (t,y)) x := (Z.state t).smooth.continuous.continuousAt
  exact a.lapse.continuous.continuousAt.mul ((smoothPair w).continuousAt.comp
    (f := fun y => (Z.shear t y,Z.covector (t,y),Z.rate Z.covector t y))
    ((a.shearRegular hx).continuousAt.prodMk_nhds (c.prodMk_nhds (a.rateRegular hx))))

end Solution
end History
end Gravity.ClockRecursion.Space
