module
public import Gravity.ClockBoundary
public import Gravity.TorusADMOpen

/-! The four momentum readings use the same cotangent translation
as the spatial momentum. No field equations enter the identity. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockADM
open TorusConnection TorusShiftRate TorusDensitized TorusCotangent TorusNormalTrace
open TorusJetCoefficients (pairing flux)
open TorusADM (Split space Shift Spatial normal)
open TorusCoordinates (Mat)
open TorusPivot (Symmetric)
open HarmonicJets (Index Vec)
open scoped Matrix.Norms.Operator Matrix ContDiff Topology
variable {G : Mat} {N : ℝ} {β : Shift} {A C : Tensor}

open TorusJetDensity TorusTranslationForm TorusPhysicalMomentum
open TorusFrame (Components)
open TorusCoefficients (order)
open TorusSpacetime (Field)
open TorusParseval (Torus)
open TorusHamiltonian (metric mom)
open TorusModes (Phase)
open TorusADMOpen (lapse)
open Filter

def reading (B : ℝ) (G : Mat) (d : Fin 3 → Mat) (b : Components) (f : Vec) :=
  b ⬝ᵥ encode (vertical G (along (lapse G) (shift G) f)) - offset B G (lapse G) d f

theorem readLapse (a : Split G N β) : lapse G = N := by
  rw [lapse,TorusADMOpen.identify a,Real.sqrt_sq a.lapse.le]

def row (G : Mat) (f : Vec) := along (lapse G) (shift G) f

def multiplier (B : ℝ) (G : Mat) (c f : Vec) :=
  -B * H G 0 0 * (row G f ⬝ᵥ c)

theorem covector {x : TorusLocal.Point} {B : ℝ} {b : Components} (a : Split (base x) N β)
    (d : ∀ v, fderiv ℝ (TorusLocal.integrand B TorusTetrad.localFrame) x
      (TorusBlocks.put none v) = b ⬝ᵥ v) (f : Vec) :
    reading B (base x) (spatialJet x) b f = multiplier B (base x) (gauge x) f := by
  have s : Symmetric (base x) := TorusTetrad.symmetry _
  let v := along N β f
  have e : encode (vertical (base x) v) 10 = 0 := rfl
  have j := TorusMetricVariation.differentiated (TorusADM.chart a) B e 0
  rw [inverseEncode (verticalSym s v)] at j
  rw [show TorusCurrent.slot 0 = none from rfl] at j
  dsimp only [v] at j
  rw [reading,multiplier,row,readLapse a,readShift a,← d,j]
  change pairing (flux B (gamma (base x) (tangent x)) (gauge x) 0)
      (fderiv ℝ H (base x) (vertical (base x) v)) - _ = _
  rw [penalty a s]
  dsimp only [v]
  rw [action a s (TorusJetDensity.sym x)]
  unfold spatialJet
  ring

def lambda {s : ℕ} (h : 3 ≤ s) (B : ℝ) (x : Phase) (z : Torus) (f : Vec) :=
  reading B (metric h x z) (TorusSiteRead.d h x z) (mom h x z) f

theorem site {s : ℕ} {I : Set ℝ} {X : Field} {t B : ℝ}
    (h : 6 ≤ s) (nz : B ≠ 0) (o : IsOpen I) (u : TorusSpacetime.Smooth I X)
    (r : TorusEuler.regular I X) (t0 : t ∈ I) (z : Torus)
    (a : Split (TorusRecovery.spacetime X t z) N β) (f : Vec) :
    lambda (order h) B (TorusDynamical.lift B h X t) z f =
      multiplier B (TorusRecovery.spacetime X t z) (gauge (TorusSpacetime.jet X t z)) f := by
  have e : TorusSiteRead.d (order h) (TorusDynamical.lift B h X t) z =
      spatialJet (TorusSpacetime.jet X t z) := funext (TorusPointMomentum.spatial h o u t0 z)
  rw [lambda,e,TorusPhysicalMomentum.metric h u t0]
  exact covector (x := TorusSpacetime.jet X t z) a
    (fun v => TorusPointMomentum.point h nz o u r t0 v z) f

end Gravity.ClockADM
