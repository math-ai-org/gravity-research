module
public import Gravity.ClockInstantIntegral

/-! Recover both pieces of Cauchy data of the linearized gauge
from the vertical and rate pairings. This supplies the converse
needed to test one constraint impulse against another. -/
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

include hg sol data op ins

theorem Orbit.detect (e : ∀ i, symplectic 0 (clock h g R i) x = 0)
    (r : ∀ i, symplectic 0 (sendAt h g R L i true) x = 0) : p.silent := by
  let v := p.probe hg sol
  obtain ⟨_,o,s,w,b,_⟩ := ClockWave.background hg data sol
  obtain ⟨_,_,a,l⟩ := v.tangent.smooth
  have d := p.gaugeValue hg sol data e
  have c : ∀ z i, p.speed i (0,z) = 0 := by
    apply ClockProbe.reconstruct (X := R) (t := 0) (u := p.speed)
      ⟨_,o,s T.zero,w,b⟩ (nonzero hg) (fun i => (l _ (a T.zero) i).diff 0)
    intro j
    rw [← p.ratePair hg sol op data ins d j, r, neg_zero]
  apply (p.kernel hg sol data).mpr
  refine ⟨d,fun z i => ?_⟩
  have all (i j : Index) : diff j (p.signal i) (0,z) = 0 := by
    cases j using Fin.cases with
    | zero => exact c z i
    | succ j =>
      have f : TorusPartial.smooth (p.signal i) (0,z) := (l _ (a T.zero) i).smooth z
      rw [TorusPartial.diffAlong f]
      have t : (fun r => p.signal i (TorusPartial.line (0,z) j.succ r)) = fun _ => 0 :=
        funext fun _ => d _ i
      rw [t,deriv_const]
  simp [ClockWave.constraint,ClockWave.correction,TorusEinstein.projection,
    TorusEinstein.reverse,TorusEinstein.trace,all]

theorem constraintSilent (p : Orbit h g T R (sendAt h g R L j false)) : p.silent :=
  p.detect hg sol op data ins
    (fun i => ClockProbe.skew _ _ (constraintsClock hg sol h L j i))
    (fun i => ClockProbe.skew _ _ (constraintsRate hg sol op data j i))

theorem Orbit.rateZero (e : p.silent) (i : K × Index) :
    symplectic 0 (sendAt h g R L i true) x = 0 := by
  have d := p.ratePair hg sol op data ins ((p.kernel hg sol data).mp e).1 i
  have s : ∀ z k, p.speed k (0,z) = 0 := fun z k => p.vanish hg sol data e z k 0
  simpa [ClockProbe.response,ClockADM.multiplier,dotProduct,s] using d

end Gravity.ClockApprox.Initial
