module
public import Gravity.ClockInstantSignal

/-! Symplectic tests for the three initial directions. In the rate test
both transport and the moving test field are differentiated. -/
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
variable (ins : lift (coupling g) h R 0 ∈ region (system (2*n) (model (coupling g) h)))

theorem antisym (s : ℕ) (x y : Phase) :
    symplectic s x y = -symplectic s y x := by
  exact (neg_sub (TorusModes.pair s x.snd (lower 1 y.fst))
    (TorusModes.pair s y.snd (lower 1 x.fst))).symm

include ins in
theorem Orbit.exchange (q : Orbit h g T R y) :
    symplectic (2*n) (p.u 0) (deriv q.u 0) =
      -symplectic (2*n) (deriv p.u 0) (q.u 0) := by
  rw [antisym, q.velocity, p.velocity, symmetric ins]

include sol
theorem Orbit.gaugeTest (j : K × Index) :
    symplectic 0 (clock h g R j) x =
      fderiv ℝ (ClockLocal.G h (coupling g) j) (lift (coupling g) h R 0) (p.u 0) := by
  conv_lhs => rw [← p.start]
  exact ClockSource.gaugeLaw h sol T.zero 1 j.1 j.2 _

include hg in
theorem Orbit.admTest (L : ℕ → ℝ → Op Phase) (j : K × Index) :
    symplectic 0 (sendAt h g R L j false) x =
      fderiv ℝ (ClockLocal.C h (coupling g) j) (lift (coupling g) h R 0) (p.u 0) := by
  conv_lhs => rw [← p.start]
  unfold sendAt inserted initial
  simp only [Bool.false_eq_true, ite_false, ← TorusOrders.add]
  exact ClockSource.admLaw h (TorusCauchyLimit.nonzero hg) sol T.zero 1 j.1 j.2 _

include hg op ins in
theorem Orbit.rateTest (j : K × Index) :
    HasDerivAt (fun t => fderiv ℝ (ClockLocal.G h (coupling g) j)
      (lift (coupling g) h R t) (p.u t)) (-symplectic 0 (sendAt h g R L j true) x) 0 := by
  obtain ⟨q⟩ := orbit hg sol h (frameSmooth sol h j)
  let F := frame h (coupling g) R j
  have d : HasDerivAt F (deriv F 0) 0 := (frameDiff sol h j).differentiableAt.hasDerivAt
  have a := ((symplectic (2*n)).hasFDerivAt.comp_hasDerivAt 0 d).clm_apply p.derivative
  have b : F 0 = q.u 0 := TorusOrders.injective _ ((frameValue sol h j).trans q.start.symm)
  conv => arg 2; rw [← pulseAt sol op q,← p.start, down, antisym,neg_neg,map_sub,
    antisym _ _ (deriv F 0),sub_eq_add_neg,p.exchange ins q,← b,neg_neg,add_comm,← antisym]
  apply a.congr_of_eventuallyEq
  filter_upwards [frameLaw sol h j] with t ht
  exact (ht (p.u t)).symm.trans (down _ _ _)

end Gravity.ClockApprox.Initial
