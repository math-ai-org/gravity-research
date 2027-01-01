module
public import Gravity.ClockFamilyTransport
public import Gravity.ClockJointSmearing
public import Gravity.ClockNormingChannels

/-! The two operator families use the same spin device, row rotation,
test ball and encoding window. Their clock rate is a commutator. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockBall
open Filter Set Topology
open scoped ContDiff
open SpinRows SpinWave SpinFourier SpinChart SpinRealization
open ClockDecode ClockQuadratureTime ClockHamilton ClockPhaseSpace ClockCutoff ClockExperiment
open TorusModes TorusScheme TorusLimit TorusLegendre TorusDynamical
open scoped ComplexInnerProductSpace ComplexConjugate
open ClockProbe (Channel)
open HarmonicJets (Index)
variable {profile : Profile} [Coding profile] {s m : ℕ} {L : Coefficients}
  {B : ℝ} (h : 6 ≤ s) (nz : B ≠ 0)

variable (D : Apparatus s L m) (z : Modes m)

def lens : Window (chart m) D.o (band s L m) :=
  Classical.choice (window (chart m) D.span (atlas m).smooth (TorusScheme.compact _ _ _)
    (TorusScheme.regular _ _ _))

def arm (b : Bool) : Symbols (Fin D.m) Tests :=
  lift (lens D) (filteredTest h B m b) (jointSmooth h nz m b)

def full : ClockBoson.Device (Spin m) (Fin D.m) Tests :=
  assemble (coeff D) D.f (arm h nz D false) (arm h nz D true)
    (rotate (unitary (chart m) z) D.o) (hermitian _ D.ho) (rotatedLaw _ (law D))
    (rowPos m) D.hf D.symbol.1 compactTests

theorem aligned (reg : ‖encode (chart m) z‖ < 1) : Aligned D (full h nz D z) z := by
  refine ⟨rfl,rfl,law D,?_⟩
  have e : unitary (chart m) z (row (chart m) z) = ClockPackets.reference := by
    simpa only [ClockDecode.unitary,seed,reg,↓reduceIte] using (frame (chart m) z).choose_spec
  exact congrArg point (center _ D.o e)

theorem testedFull {a b : ℝ} (hab : a ≤ b) :
    ∃ t : Finset Channel, tested (full h nz D z) (fun i : ↥t => direction i) a b :=
  channels _ _ hab summable rfl (arm h nz D false).op (arm h nz D true).op rfl rfl

theorem compatible (b : Bool) (j : Channel) (x : Modes m) (hx : x ∈ band s L m) :
    Represents (chart m) D.o ((arm h nz D b).op (direction j))
      (if b then (ClockLocal.sources h L nz m).G j else (ClockLocal.sources h L nz m).C j) x := by
  have a := faithful (lens D) (filteredTest h B m b) (jointSmooth h nz m b) (direction j) x hx
  change Represents _ _ _ (ClockLocal.cutoff h m (smear h B b (direction j))) x at a
  rw [onDirection] at a
  cases b <;> exact a

theorem pairing {T : Slab} {Z : ℝ → Modes m} (sol : Path s L m Z T)
    (i j : Channel) (r t : ℝ) (hr : r ∈ T.closed) (ht : t ∈ T.closed) :
    let W := full h nz D (Z 0)
    let A := ClockLocal.sources h L nz m
    let x := fun k => response ((resolution s L).smooth m) sol (A.regC k) (A.regG k)
    form (ClockBoson.symplectic (Spin m)) (mode W (direction i) r) (mode W (direction j) t) =
      ⟪(x i).val r,operator ((x j).val t)⟫ := by
  intro W A x
  have a := aligned h nz D (Z 0) (TorusScheme.regular _ _ _ _ (sol 0 T.zero).1)
  exact ClockHamilton.pair D W ((resolution s L).smooth m) sol a (TorusScheme.regular _ _ _)
    direction A.regC A.regG (compatible h nz D false) (compatible h nz D true)
    i j r t hr ht

end Gravity.ClockBall
