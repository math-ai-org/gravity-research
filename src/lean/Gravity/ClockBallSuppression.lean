module
public import Gravity.ClockBallDevice

/-! Pick a finite norming set at each resolution. The state produced by
the covariance estimate works for the entire H⁶ ball. -/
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
variable {Z : ∀ m, ℝ → Modes m} {T : Slab} (D : ∀ m, Apparatus s L m)

def experiment (init : ∀ m, Modes m) (m : ℕ) := full h nz (D m) (init m)

theorem suppression (flow : FiniteFlow s L Z T) {init : ∀ m, Modes m}
    (start : ∀ m, Z m 0 = init m)
    {y : Channel → Curve T.lo T.hi Phase}
    (estimate : Estimates (ClockLocal.sources h L nz) Z T y)
    (iso : ∀ i j r t, r ∈ T.closed → t ∈ T.closed →
      symplectic 0 ((y i).val r) ((y j).val t) = 0) :
    let W := experiment h nz D init
    ∃ u : ∀ m, ClockPackets.Family (Spin m),
      (∀ m, ClockBoson.prepared (W m) (u m)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ᶠ J in atTop, ∀ t ∈ T.closed,
        ∀ r ∈ unitBall, 4 * ClockBoson.signal (W m) (u m) J t r ^ 2 < ε := by
  classical
  intro W
  let A := ClockLocal.sources h L nz
  choose S k₀ using fun m => testedFull h nz (D m) (init m) T.ordered
  let e := fun m => (Function.Embedding.subtype (fun i => i ∈ S m))
  obtain ⟨C,b⟩ := estimate.growth
  obtain ⟨N,k⟩ := eventually_atTop.1 b
  let x := fun m => ClockExperiment.finite A Z T (max m N)
  have eq : ∀ᶠ m in atTop, x m = ClockExperiment.finite A Z T m := by
    filter_upwards [eventually_ge_atTop N] with m hm
    simp [x,max_eq_left hm]
  refine ClockQuadratureTime.joint W T.ordered
    (fun m (i : ↥(S m)) => direction i.val) k₀ operator ClockPhaseSpace.symmetric e
    x (fun i => embedCurve (T := T) (y i)) (C := C) ?_ ?_ ?_ ?_ ?_ ?_
  · intro i t ht
    exact (estimate.value i t ht).congr' (eq.mono fun m h => by simp only [h,A])
  · intro lt i t ht
    exact (estimate.rate lt i t ht).congr' (eq.mono fun m h => by simp only [h,A])
  · exact fun m i t ht => (k _ (le_max_right m N) i t ht).1
  · exact fun lt m i t ht => (k _ (le_max_right m N) i t ht).2 lt
  · filter_upwards [eq,flow] with m hm sol i j r t hr ht
    have p : Path s L m (Z m) T := sol
    rw [hm,show W m = full h nz (D m) (init m) from rfl,← start m]
    simp only [ClockExperiment.finite,dite_eq_left p]
    exact pairing h nz (D m) p i.val j.val r t hr ht
  intro i j r t hr ht
  simp only [embedCurve,Function.comp_apply,ClockPhaseSpace.pairing,iso i j r t hr ht,
    Complex.ofReal_zero,mul_zero]

end Gravity.ClockBall
