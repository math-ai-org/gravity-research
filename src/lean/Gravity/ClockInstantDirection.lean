module
public import Gravity.ClockInstantDifference

/-! The actual Hamiltonian rate direction annihilates both phase
readings. This step uses the projected Bianchi identity, not a
postulate about the Poisson bracket of two constraints. -/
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

include hg sol data op
theorem rateSilent (p : Orbit h g T R (sendAt h g R L j true)) : p.silent := by
  obtain ⟨q⟩ := orbit hg sol h (frameSmooth sol h j)
  have e := TorusOrders.injective _ (p.start.trans (pulseAt sol op q).symm)
  have m (z : Torus) (v : Vec) (b : Bool) :
      HasDerivAt (fun r => measured h (coupling g) z v b (lift (coupling g) h (p.family r) 0)) 0 0 := by
    have d := p.testDerivative hg sol (p.sub T.zero)
      (regularReading h p.valid.self_of_nhds (nonzero hg) z v b)
    rwa [e,q.difference hg sol data] at d
  exact ⟨fun z v => m z v true,fun z v => m z v false⟩

omit data op in
theorem Orbit.pairings (e : p.silent) (L : ℕ → ℝ → Op Phase) (j : K × Index) :
    symplectic 0 (sendAt h g R L j false) x = 0 ∧ symplectic 0 (clock h g R j) x = 0 := by
  let v := p.probe hg sol
  have b := v.zero e j
  rw [p.admTest hg sol, p.gaugeTest sol]
  exact ⟨(ClockLocal.linearC v T.zero hg j).trans b.1,
    (ClockLocal.linearG v T.zero j).trans b.2⟩

omit data op in
theorem constraintsClock (h : 6 ≤ 2*n) (L : ℕ → ℝ → Op Phase) (i j : K × Index) :
    symplectic 0 (sendAt h g R L i false) (clock h g R j) = 0 := by
  obtain ⟨q⟩ := orbit hg sol h (frameSmooth sol h j)
  exact (q.pairings hg sol (q.generated hg sol) L i).1

theorem constraintsRate (i j : K × Index) :
    symplectic 0 (sendAt h g R L i false) (sendAt h g R L j true) = 0 := by
  have s := smooth h (nonzero hg) sol op (j.1,true,j.2) T.zero
  obtain ⟨p⟩ := orbit hg sol h s
  exact (p.pairings hg sol (rateSilent hg sol op data p) L i).1

end Gravity.ClockApprox.Initial
