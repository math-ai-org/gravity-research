module
public import Gravity.ClockInvertMomentum

/-! Define the ADM readings on Hamiltonian phase space before choosing
an orbit. The six momenta and the scalar momentum are independent inputs. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockSlice
open TorusPartial TorusCoordinateField TorusBianchi
open TorusSpacetime (Field)
open HarmonicJets (Index Vec)
open TorusParseval (Torus)
open TorusADMOpen (time drift)
open TorusCauchy (Data dx lie)
open TorusADM (space Split Shift Spatial)
open TorusCoordinates (Mat)
open ClockADM (chartAt)
open Set Filter Topology
open scoped Matrix.Norms.Operator Matrix
variable {X : Field} {t : ℝ}

open TorusModes (Phase)
open TorusDynamical (lift)
open TorusCoefficients (order)
open TorusSiteRead (q pi)
variable {s : ℕ} {B : ℝ}

def valid (h : 3 ≤ s) (y : Phase) := TorusSiteRead.regular h y

def phaseData (h : 3 ≤ s) (B : ℝ) (y : Phase) (v : valid h y) : Data where
  q := q h y
  k z := recover B (q h y z) (TorusSiteRead.pi h B y z)
  φ z := TorusChain.position h y.fst z 10
  π z := TorusHamiltonian.mom h y z 10
  N z := TorusADMOpen.lapse (TorusHamiltonian.metric h y z)
  β z := TorusCotangent.shift (TorusHamiltonian.metric h y z)
  positive z := by obtain ⟨_,_,a⟩ := v z; exact a.positive
  lapse z := by obtain ⟨_,_,a⟩ := v z; rw [ClockADM.readLapse a]; exact a.lapse
  symmetric z i j := (symmetric (TorusSiteRead.sym h y z) B _).apply j i

def constraint (h : 3 ≤ s) (B : ℝ) (y : Phase) (z : Torus) (f : Vec) : ℝ := by
  classical
  exact if v : valid h y then pulse B (phaseData h B y v) z f else 0

def measured (B : ℝ) (X : Field) (t : ℝ) (z : Torus) (f : Vec) : ℝ := by
  classical
  exact if a : chartAt X t then pulse B (canonical a) z f else 0

theorem regularLift (h : 6 ≤ s) (B : ℝ) (a : chartAt X t) :
    valid (order h) (lift B h X t) := by
  obtain ⟨_,_,ht,u,b⟩ := a
  intro z
  rw [TorusPhysicalMomentum.metric h u ht]
  exact ⟨_,_,b t ht z⟩

theorem dataEq {D R : Data} (q : D.q = R.q) (k : D.k = R.k) (φ : D.φ = R.φ)
    (π : D.π = R.π) (N : D.N = R.N) (β : D.β = R.β) : D = R := by
  cases D;cases R;simp_all

theorem extract (h : 6 ≤ s) (nz : B ≠ 0) (a : chartAt X t) :
    phaseData (order h) B (lift B h X t) (regularLift h B a) = canonical a := by
  have e := liftMatches h nz a
  have l : ∀ z, TorusHamiltonian.metric (order h) (lift B h X t) z =
      TorusRecovery.spacetime X t z := by
    obtain ⟨_,_,ht,u,_⟩ := a
    exact TorusPhysicalMomentum.metric h u ht B
  refine dataEq (funext fun z => (e z).1) ?_ (funext fun z => (e z).2.1)
    (funext fun z => (e z).2.2.2) ?_ ?_
  · funext z
    change recover B (q _ _ z) (TorusSiteRead.pi _ B _ z) = _
    rw [(e z).1,(e z).2.2.1,recoverP nz]
  · exact funext fun z => congrArg TorusADMOpen.lapse (l z)
  exact funext fun z => congrArg TorusCotangent.shift (l z)

theorem liftConstraint (h : 6 ≤ s) (nz : B ≠ 0) (a : chartAt X t) (z : Torus) (f : Vec) :
    constraint (order h) B (lift B h X t) z f = measured B X t z f := by
  rw [constraint,dite_eq_left (regularLift h B a),extract h nz a,measured,dite_eq_left a]

end Gravity.ClockSlice
