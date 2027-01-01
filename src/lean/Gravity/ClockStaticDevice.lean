module
public import Gravity.ClockStaticGuard

/-! The static spin encoding uses the full regular ball, and the
unsmeared integral of the density as its time Hamiltonian. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockStatic
open Filter Set Topology
open TorusModes TorusParseval TorusScheme
open ClockLocal (Jet)
open SpinChart SpinRealization SpinRows SpinWave SpinFourier
open ClockDecode
open ClockExperiment (Spin)
open scoped ComplexConjugate ComplexInnerProductSpace ContDiff
variable {s m : ℕ} (h : 6 ≤ s) {F G : Jet → ℝ} {x : Phase} (r : Regular h x F)
  {profile : Profile} [Coding profile] (U : Set Torus)

def region (m : ℕ) := Metric.closedBall (0 : Modes m) (TorusScheme.bound m)

theorem large (s : ℕ) (x : Phase) : ∀ᶠ m in atTop, seed s m x ∈ region m := by
  filter_upwards [(TorusEmbedding.seed s x).norm.eventually (gt_mem_nhds
      (show ‖x‖ < ‖x‖+1 by linarith)),grows.eventually (eventually_ge_atTop (‖x‖+1))]
    with m hm b
  rw [region,Metric.mem_closedBall,dist_zero_right]
  exact ((TorusEmbedding.normEmbed s m _).trans hm.le).trans b

theorem inside (m : ℕ) (z : Modes m) (hz : z ∈ region m) : ‖encode (chart m) z‖ < 1 := by
  have k := Metric.mem_closedBall.mp hz
  rw [dist_zero_right] at k
  have p := (le_div_iff₀ (SpinStandard.positive (rowPos m))).mp k
  rw [mul_comm] at p
  exact ((atlas m).small ((Coding.axes m).symm z) (by simpa using p)).trans (by norm_num)

def total (m : ℕ) (z : Modes m) := TorusCoefficients.average ((patch h r).choose (filtered s m z))

def apparatus (m : ℕ) : SpinContinuum.Device (chart m) (region m) (total h r m) :=
  Classical.choice (SpinContinuum.construct (chart m) (atlas m).smooth (isCompact_closedBall _ _)
    (inside m) (fun _ _ => Eventually.of_forall fun _ =>
      (TorusCoefficients.average.contDiff.comp
        ((patch h r).choose_spec.1.comp (filtered s m).contDiff)).contDiffAt))

def symbol (a : Regular h x G) (m : ℕ) : ClockBall.Symbols (Fin (apparatus h r m).m) H :=
  ClockBall.lift (Classical.choice (ClockBall.window (chart m) (apparatus h r m).span
    (atlas m).smooth (isCompact_closedBall _ _) (inside m))) (read h a m) (regularRead h a m)

theorem represents (a : Regular h x G) (v : H) {z : Modes m} (hz : z ∈ region m) :
    Represents (chart m) (apparatus h r m).o ((symbol h r a m).op v) (read h a m v) z :=
  ClockBall.faithful _ (read h a m) (regularRead h a m) v z hz

def off (ι : Type) [Fintype ι] : ClockBall.Symbols ι H where
  op := 0
  smooth := contDiff_const
  real _ _ := map_zero _
  support := ⟨∅,isCompact_empty,fun _ => by simp⟩

def coeff (m : ℕ) :=
  (SpinExistence.constants (apparatus h r m).ho (apparatus h r m).span).choose

theorem law (m : ℕ) : LieLaw (apparatus h r m).o 1 (coeff h r m) :=
  (SpinExistence.constants (apparatus h r m).ho (apparatus h r m).span).choose_spec

def device (m : ℕ) : ClockBoson.Device (Spin m) (Fin (apparatus h r m).m) H :=
  let D := apparatus h r m
  ClockBall.assemble (coeff h r m) D.f (symbol h r r m) (off _)
    (rotate (ClockDecode.unitary (chart m) (seed s m x)) D.o) (hermitian _ D.ho)
    (rotatedLaw _ (law h r m)) (rowPos m) D.hf D.symbol.1 (compact U)

theorem aligned (hz : seed s m x ∈ region m) :
    Aligned (apparatus h r m) (device h r U m) (seed s m x) := by
  refine ⟨rfl,rfl,law h r m,?_⟩
  let z := seed s m x
  have e : ClockDecode.unitary (chart m) z (row (chart m) z) = ClockPackets.reference := by
    simpa only [ClockDecode.unitary,ClockDecode.seed,inside m z hz,↓reduceIte] using
      (frame (chart m) z).choose_spec
  exact congrArg point (center _ (apparatus h r m).o e)

end Gravity.ClockStatic
