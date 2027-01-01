module
public import Gravity.ClockInstantReadings

/-! Compare the transported clock vector with the vertical vector on
the moving background. The difference vanishes at the initial event,
so differentiation leaves only the velocity difference. -/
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

theorem subtractFrame {F : Phase → ℝ} (d : ContDiffAt ℝ ∞ F (U 0))
    (l : DifferentiableAt ℝ U 0) (v : DifferentiableAt ℝ V 0) (w : DifferentiableAt ℝ W 0)
    (e : V 0 = W 0) (a : ∀ᶠ t in 𝓝 (0:ℝ), fderiv ℝ F (U t) (W t) = 0) :
    deriv (fun t => fderiv ℝ F (U t) (V t)) 0 =
      fderiv ℝ F (U 0) (deriv V 0 - deriv W 0) := by
  have b := ((d.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).comp 0 l
  have r := b.hasDerivAt.clm_apply (v.hasDerivAt.fun_sub w.hasDerivAt)
  simp only [e,sub_self,map_zero,zero_add] at r
  apply HasDerivAt.deriv
  apply r.congr_of_eventuallyEq
  filter_upwards [a] with t ht
  simp only [Function.comp_apply,map_sub,ht,sub_zero]

include hg sol
theorem Orbit.generated : q.silent := by
  apply ClockTranslation.insertion (j := j) hg (q.probe hg sol) T.zero
  have b : q.u 0 = frame h (coupling g) R j 0 :=
    TorusOrders.injective _ (q.start.trans (frameValue sol h j).symm)
  change ClockTranslation.Generates h _ _ (q.u 0) j
  rw [b]
  exact (frameLaw sol h j).self_of_nhds

theorem Orbit.testDerivative {F : Phase → ℝ} {t : ℝ} (a : t ∈ p.I)
    (d : ContDiffAt ℝ ∞ F (lift (coupling g) h R t)) :
    HasDerivAt (fun r => F (lift (coupling g) h (p.family r) t))
      (fderiv ℝ F (lift (coupling g) h R t) (p.u t)) 0 := by
  have b : p.family 0 = R := (p.probe hg sol).tangent.origin
  exact (d.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (p.law.differential (nonzero hg) a) (by rw [b])

include data in
theorem Orbit.difference (z : Torus) (v : Vec) (b : Bool) :
    fderiv ℝ (measured h (coupling g) z v b) (lift (coupling g) h R 0)
      (deriv q.u 0 - deriv (frame h (coupling g) R j) 0) = 0 := by
  let F := measured h (coupling g) z v b
  let U := lift (coupling g) h R
  have d : ∀ᶠ t in 𝓝 (0:ℝ), ContDiffAt ℝ ∞ F (U t) :=
    q.valid.mono fun _ a => regularReading h a (nonzero hg) z v b
  have m := q.generated hg sol
  have l : Vanishes (fun r t => measured h (coupling g) t.2 v b (lift (coupling g) h (q.family r) t.1)) z := by
    cases b
    · exact q.constraintZero hg sol data m z v
    exact q.sampledZero hg sol data m z v
  have e : q.u 0 = frame h (coupling g) R j 0 :=
    TorusOrders.injective _ (q.start.trans (frameValue sol h j).symm)
  rw [← subtractFrame d.self_of_nhds (liftDiff hg sol h) q.derivative.differentiableAt
    (frameDiff sol h j).differentiableAt e ?_]
  · refine Eq.trans (Filter.EventuallyEq.deriv_eq ?_) l.rate
    filter_upwards [d,q.law.opens.mem_nhds (q.sub T.zero)] with t r ht
    exact (q.testDerivative hg sol ht r).deriv.symm
  filter_upwards [q.valid,frameLaw sol h j] with _ a c
  exact fixedReading a c (nonzero hg) z v b

end Gravity.ClockApprox.Initial
