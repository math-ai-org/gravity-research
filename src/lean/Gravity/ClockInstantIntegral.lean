module
public import Gravity.ClockInstantGauge

/-! Pass the measured time derivative through the spatial average
using the derivative in the continuous field norm. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockApprox.Initial
open TorusModes TorusLegendre TorusScheme TorusTail
open TorusParseval (K Torus)
open TorusDynamical (lift)
open TorusSpacetime (Field)
open TorusFromData (Evolution)
open TorusCauchy (Data)
open TorusConcrete (model)
open TorusCauchyLimit (coupling)
open HarmonicJets (Index)
open ClockSource (rate gauge adm)
open SpatialEnergy (Op)
open Filter Set Topology LegendreFlow
open scoped ContDiff
variable {s n : ℕ} {B g t : ℝ} {T S : Slab} {I : Set ℝ} {C : Coefficients}
  {L : ℕ → ℝ → Op Phase} {U V W : ℝ → Phase} {D : Data} {R : Field}

variable {h : 6 ≤ 2*n} {x y : Phase} {j : K × Index}
variable (hg : g ≠ 0) (sol : Evolution (coupling g) D T R)
  (op : Operators (2*n) (model (coupling g) h) T (lift (coupling g) h R) L)
  (p : Orbit h g T R x)
open TorusCauchyLimit (calibration nonzero)
open TorusPartial (Event diff)
open TorusCoordinateField (J G)
open ClockJoint (Vanishes Joint)
open ClockSlice (Flat)
open TorusCoefficients (order)
open HarmonicJets (Vec)
open scoped Matrix.Norms.Operator Matrix
variable (data : TorusCanonical.constraints (coupling g) D)
variable (q : Orbit h g T R (clock h g R j))
variable (ins : lift (coupling g) h R 0 ∈ region (system (2*n) (model (coupling g) h)))
open TorusCoefficients (average)
open TorusParseval (volume48)
open MeasureTheory

def Orbit.reading (j : K × Index) (t : ℝ) :=
  fderiv ℝ (ClockLocal.clockMap h (coupling g) j) (lift (coupling g) h R t) (p.u t)

include hg sol
theorem Orbit.readable (j : K × Index) : DifferentiableAt ℝ (p.reading j) 0 := by
  have d := ClockLocal.smoothG h p.valid.self_of_nhds (coupling g) j
  exact (((d.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).comp 0
    (liftDiff hg sol h)).clm_apply p.derivative.differentiableAt

omit hg sol in
theorem Orbit.mean (j : K × Index) :
    ∀ᶠ t in 𝓝 (0:ℝ), average (p.reading j t) =
      fderiv ℝ (ClockLocal.G h (coupling g) j) (lift (coupling g) h R t) (p.u t) := by
  filter_upwards [p.valid] with t ht
  have d := (ClockLocal.smoothG h ht (coupling g) j).differentiableAt (by simp)
  exact (DFunLike.congr_fun (average.hasFDerivAt.comp _ d.hasFDerivAt).fderiv (p.u t)).symm

theorem Orbit.localValue (j : K × Index) (z : Torus) :
    ∀ᶠ t in 𝓝 (0:ℝ), p.reading j t z =
      deriv (fun r => ClockADM.sampled h (coupling g) (p.family r) t z (ClockProbe.test j z)) 0 := by
  have e : p.family 0 = R := (p.probe hg sol).tangent.origin
  filter_upwards [p.valid,p.law.opens.mem_nhds (p.sub T.zero)] with t a ht
  have d := (ClockLocal.smoothG h a (coupling g) j).differentiableAt (by simp)
  have v := d.hasFDerivAt.comp_hasDerivAt_of_eq 0 (p.law.differential (nonzero hg) ht)
    (by rw [show ClockSpatial.vary h R p.u 0 = R from e])
  have b := (ContinuousMap.evalCLM ℝ z : C(Torus,ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 v
  symm
  apply HasDerivAt.deriv
  apply b.congr_of_eventuallyEq
  exact (p.law.charts ht).mono fun _ l =>
    ClockLocal.valueG h (ClockSlice.regularLift h (coupling g) l) _ j z

include data in
theorem Orbit.averageSlope (e : ∀ z i, p.signal i (0,z) = 0) (j : K × Index) :
    average (deriv (p.reading j) 0) = ClockProbe.response (coupling g) R p.speed 0 j := by
  apply integral_congr_ae
  filter_upwards with z
  have b := (ContinuousMap.evalCLM ℝ z : C(Torus,ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0
    (p.readable hg sol j).hasDerivAt
  exact b.deriv.symm.trans ((EventuallyEq.deriv_eq (p.localValue hg sol j z)).trans
    (p.gaugeSlope hg sol data e z (ClockProbe.test j z)))

include data op ins in
theorem Orbit.ratePair (e : ∀ z i, p.signal i (0,z) = 0) (j : K × Index) :
    -symplectic 0 (sendAt h g R L j true) x = ClockProbe.response (coupling g) R p.speed 0 j := by
  have d := average.hasFDerivAt.comp_hasDerivAt 0 (p.readable hg sol j).hasDerivAt
  exact ((p.rateTest hg sol op ins j).unique (d.congr_of_eventuallyEq (EventuallyEq.symm (p.mean j)))).trans
    (p.averageSlope hg sol data e j)

end Gravity.ClockApprox.Initial
