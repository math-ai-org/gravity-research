module
public import Gravity.ClockInstantSilent

/-! Initial-time isotropy is independent of any positive time
of existence for a solution of the nonlinear equations. -/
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

include hg sol op data ins

theorem isotropic (i j : ClockProbe.Channel) :
    symplectic 0 (inserted h (lift (coupling g) h R) (coupling g) L i 0)
      (inserted h (lift (coupling g) h R) (coupling g) L j 0) = 0 := by
  obtain ⟨p⟩ := orbit hg sol h (smooth h (nonzero hg) sol op j T.zero)
  have e : p.silent := by
    rcases j with ⟨k,(_|_),j⟩
    · exact constraintSilent (j := (k,j)) hg sol op data ins p
    exact rateSilent (j := (k,j)) hg sol op data p
  rcases i with ⟨k,(_|_),i⟩
  · exact (p.pairings hg sol e L (k,i)).1
  exact p.rateZero hg sol op data ins e (k,i)

end Gravity.ClockApprox.Initial

namespace Gravity.ClockExperiment
open SpinRows SpinWave SpinFourier SpinChart SpinRealization
open ClockDecode ClockQuadratureTime ClockHamilton ClockPhaseSpace ClockCutoff
open TorusModes TorusScheme TorusLimit TorusLegendre TorusDynamical
open Set Filter Topology
open scoped ComplexInnerProductSpace ComplexConjugate
open TorusCauchyLimit (coupling)
open TorusSpacetime (Field)
open TorusCauchy (Data)
open TorusFromData (Evolution)
open TorusEmbedding (project)
open HarmonicJets (Index)
open ClockProbe (Variation Channel)
open TorusTail (smoother)
variable {g : ℝ} {n : ℕ} {T : Slab} {X : Field}

theorem compactEstimate (hg : g ≠ 0) (h : 6 ≤ 2*n)
    (d : Data) (adm : TorusCanonical.constraints (coupling g) d)
    (sol : Evolution (coupling g) d T X) :
    letI := TorusSpinAxes.setup hg
    let B := coupling g
    let C := TorusConcrete.model B h
    let A := ClockLocal.sources h C (TorusCauchyLimit.nonzero hg)
    ∀ Z : ∀ m, ℝ → Modes m, FiniteFlow (2*n) C Z T →
      TorusRealization.Spectral (2*n) (TorusDynamical.lift B h X) Z T →
      ∃ y : Channel → ClockProbe.Path T, Estimates A Z T y ∧ ∀ i j r t,
        r ∈ T.closed → t ∈ T.closed → symplectic 0 ((y i).val r) ((y j).val t) = 0 := by
  let inst := TorusSpinAxes.setup hg
  intro B C A Z flow spec
  have nz := TorusCauchyLimit.nonzero hg
  by_cases wide : T.lo < T.hi
  · exact classicalEstimate wide hg h d adm sol Z flow spec
  obtain ⟨L,op,ins⟩ := ClockApprox.flux h nz sol
  refine ⟨_,ClockApprox.Initial.estimate h wide nz sol flow spec op ins,?_⟩
  exact fun i j _ _ _ _ => ClockApprox.Initial.isotropic hg sol op adm (ins 0 T.zero) i j

end Gravity.ClockExperiment
