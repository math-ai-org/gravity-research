module
public import Gravity.ClockInstrument

/-! Only sufficiently large cutoffs need enter the regular chart. The
physical estimates below concern one normalized mode at a time. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockExperiment
open SpinRows SpinWave SpinFourier SpinChart SpinRealization
open ClockDecode ClockQuadratureTime ClockHamilton ClockPhaseSpace ClockCutoff
open TorusModes TorusScheme TorusLimit TorusLegendre TorusDynamical
open Set Filter Topology
open scoped ComplexInnerProductSpace ComplexConjugate
variable {profile : Profile} [Coding profile] {s m : ℕ} {B : Coefficients}
  {α : Type} [Fintype α] {κ : ℕ → Type} [∀ m, Fintype (κ m)] [∀ m, DecidableEq (κ m)]
  {T : Slab} {Z : ∀ m, ℝ → Modes m}
  (D : ∀ m, Apparatus s B m) (A : ∀ m, Sources s B m α)
  (e : ∀ m, κ m ↪ Mode × α) (L : ∀ m, Dynamics (D m) (A m) (e m))


abbrev Path (s : ℕ) (B : Coefficients) (m : ℕ) (Z : ℝ → Modes m) (T : Slab) :=
  Trajectory (chart m) (band s B m) (Realization.restricted (resolution s B) m) Z T

def finite (Z : ∀ m, ℝ → Modes m) (T : Slab) (m : ℕ) (i : Mode × α) :
    Curve T.lo T.hi ClockPhaseSpace.Space := by
  classical
  exact if sol : Path s B m (Z m) T then
      response ((resolution s B).smooth m) sol ((A m).regC i) ((A m).regG i)
    else ⟨fun _ => 0,fun _ => 0,fun _ _ => hasDerivAt_const _ _,continuousOn_const⟩

def embedCurve (x : Curve T.lo T.hi Phase) : Curve T.lo T.hi ClockPhaseSpace.Space where
  val := ClockPhaseSpace.lift 0 ∘ x.val
  slope := ClockPhaseSpace.lift 0 ∘ x.slope
  deriv _ ht := (ClockPhaseSpace.lift 0).hasFDerivAt.comp_hasDerivAt _ (x.deriv _ ht)
  cont := (ClockPhaseSpace.lift 0).continuous.comp_continuousOn x.cont

def small (x : Mode × α → Curve T.lo T.hi ClockPhaseSpace.Space) (C : ℝ) :=
  ∀ i t, t ∈ T.closed → ‖(x i).val t‖ ≤ C * ratio i.1 ∧
    (T.lo < T.hi → ‖(x i).slope t‖ ≤ C * ratio i.1)

structure Estimates (Z : ∀ m, ℝ → Modes m) (T : Slab) (y : Mode × α → Curve T.lo T.hi Phase) : Prop where
  value : ∀ i t, t ∈ T.closed → Tendsto (fun m => (finite A Z T m i).val t) atTop
    (𝓝 (ClockPhaseSpace.lift 0 ((y i).val t)))
  rate : T.lo < T.hi → ∀ i t, t ∈ T.closed → Tendsto
    (fun m => (finite A Z T m i).slope t) atTop (𝓝 (ClockPhaseSpace.lift 0 ((y i).slope t)))
  growth : ∃ C : ℝ, ∀ᶠ m in atTop, small (T := T) (finite A Z T m) C

def run (init : ∀ m, Modes m) (m : ℕ) := instrument (D m) (A m) (e m) (L m) (init m)

def quiet (init : ∀ m, Modes m) (u : ∀ m, ClockPackets.Family (Spin m)) (T : Slab) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ᶠ J in atTop, ∀ t ∈ T.closed,
    ∀ r ∈ ball (κ m), 4 * ClockBoson.signal (run D A e L init m) (u m) J t r ^ 2 < ε

theorem suppression (flow : FiniteFlow s B Z T) {init : ∀ m, Modes m}
    (start : ∀ m, Z m 0 = init m)
    {y : Mode × α → Curve T.lo T.hi Phase} (estimate : Estimates A Z T y)
    (iso : ∀ i j r t, r ∈ T.closed → t ∈ T.closed →
      symplectic 0 ((y i).val r) ((y j).val t) = 0) :
    ∃ u : ∀ m, ClockPackets.Family (Spin m),
      (∀ m, ClockBoson.prepared (run D A e L init m) (u m)) ∧ quiet D A e L init u T := by
  classical
  obtain ⟨C,b⟩ := estimate.growth
  obtain ⟨N,k⟩ := eventually_atTop.1 b
  let x := fun m => finite A Z T (max m N)
  have eq : ∀ᶠ m in atTop, x m = finite A Z T m := by
    filter_upwards [eventually_ge_atTop N] with m hm
    simp [x,max_eq_left hm]
  refine ClockQuadratureTime.joint (run D A e L init) T.ordered (fun _ => unitTest)
    (fun m => Or.inl (allTests _ _ _ _ _)) operator ClockPhaseSpace.symmetric e
    x (fun i => embedCurve (T := T) (y i)) (C := C) ?_ ?_ ?_ ?_ ?_ ?_
  · intro i t ht
    exact (estimate.value i t ht).congr' (eq.mono fun m h => by simp only [h])
  · intro lt i t ht
    exact (estimate.rate lt i t ht).congr' (eq.mono fun m h => by simp only [h])
  · exact fun m i t ht => (k _ (le_max_right m N) i t ht).1
  · exact fun lt m i t ht => (k _ (le_max_right m N) i t ht).2 lt
  · filter_upwards [eq,flow] with m hm sol i j r t hr ht
    have p : Path s B m (Z m) T := sol
    rw [hm,run,← start m]
    simp only [finite,dite_eq_left p]
    exact cross (D m) (A m) (e m) sol (L m) i j r t hr ht
  intro i j r t hr ht
  simp only [embedCurve,Function.comp_apply,ClockPhaseSpace.pairing,iso i j r t hr ht,
    Complex.ofReal_zero,mul_zero]

end Gravity.ClockExperiment
