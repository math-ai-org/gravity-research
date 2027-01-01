module
public import Gravity.ClockInstantKernel

/-! Apply the one-slice balance to the spacetime perturbation
reconstructed from the linearized Hamiltonian. -/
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

include hg sol data

theorem Orbit.tensorZero (e : p.silent) (z : Torus) (i j : Index) :
    Flat (fun r => ClockWave.tensor (g^2) (p.family r) i j (0,z)) := by
  let v := p.probe hg sol
  obtain ⟨_,_,_,_,_,_,b,w⟩ := ClockWave.background hg data sol
  change Flat (fun r => ClockWave.tensor (g^2) (v.family r) i j (0,z))
  refine ⟨by dsimp only; rw [v.tangent.origin]; exact w _ T.zero i j,?_⟩
  have d := ClockWave.derivative v.tangent.toLinearized b (p := (0,z)) T.zero i j
  have a : TorusStressBalance.strain v.gauge i j (0,z) = 0 := by
    change diff i (p.signal j) (0,z) + diff j (p.signal i) (0,z) = 0
    rw [p.vanish hg sol data e,p.vanish hg sol data e,add_zero]
  rwa [a] at d

theorem Orbit.matterZero (z : Torus) :
    Flat (fun r => TorusBalance.divergence (p.family r) (TorusBalance.gradient (p.family r)) (0,z)) := by
  obtain ⟨_,o,s,w,b,d,_⟩ := ClockWave.background hg data sol
  refine ⟨?_,p.law.matter (nonzero hg) (p.sub T.zero)⟩
  have k : p.family 0 = R := (p.probe hg sol).tangent.origin
  dsimp only
  rw [k]
  exact TorusBalance.wave (TorusBianchi.region o w b) (s T.zero) (d 0 T.zero).1

theorem Orbit.constraintZero (e : p.silent) (z : Torus) (v : Vec) :
    Vanishes (fun r q => ClockSlice.constraint (order h) (coupling g)
      (lift (coupling g) h (p.family r) q.1) q.2 v) z := by
  have b := ClockJoint.projectedZero p.jets p.charts (p.tensorZero hg sol data e)
    (p.matterZero hg sol data z)
  apply (ClockJoint.pulseZero p.jets p.charts.self_of_nhds (p.clockZero hg sol data e)
    b (coupling g) v).congr
  exact p.charts.mono fun _ a y => ClockJoint.value h (nonzero hg) (calibration hg) a y v

theorem Orbit.sampledZero (e : p.silent) (z : Torus) (v : Vec) :
    Vanishes (fun r q => ClockADM.sampled h (coupling g) (p.family r) q.1 q.2 v) z := by
  apply (ClockJoint.multiplierZero (p.jets z) p.charts.self_of_nhds
    (v := fun r => TorusCoordinateField.C (p.family r)) (p.clockZero hg sol data e z)
    (coupling g) v).congr
  exact p.charts.mono fun _ a y => ClockADM.measure h (nonzero hg) a y v

end Gravity.ClockApprox.Initial
