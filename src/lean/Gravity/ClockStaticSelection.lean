module
public import Gravity.ClockStaticPair
public import Gravity.ClockStaticNull

/-! At a single time the covariance construction uses only values.
The closed local span, rather than all Fourier modes, must be isotropic. -/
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
open ClockQuadratureTime
open ClockSymbol (velocity)
open ClockPackets (centerPoint)

def constant (z : Phase) : Curve 0 0 ClockPhaseSpace.Space where
  val _ := ClockPhaseSpace.lift 0 z
  slope _ := 0
  deriv _ _ := hasDerivAt_const _ _
  cont := continuousOn_const

theorem tests (m : ℕ) : ∃ t : Finset Label,
    tested (device h r U m) (fun i : ↥t => direction U i) 0 0 :=
  ClockBall.channels _ _ le_rfl (decay U) rfl (symbol h r r m).op 0 rfl rfl

theorem selection (sm : SmoothData x) (a : ClosedAt h F x U) :
    let W := device h r U
    ∃ u : ∀ m, ClockPackets.Family (Spin m), (∀ m, ClockBoson.prepared (W m) (u m)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ᶠ J in atTop, ∀ v ∈ compactTests U,
        4 * ClockBoson.signal (W m) (u m) J 0 v ^ 2 < ε := by
  classical
  intro W
  choose S k using tests h r U
  let e := fun m => Function.Embedding.subtype (fun i => i ∈ S m)
  obtain ⟨N,b⟩ := eventually_atTop.1 (bounded h sm r)
  let X := fun (m : ℕ) (i : Label) => constant (finite h F x (max m N) (direction U i))
  let Y := fun (i : Label) => constant (impulse h F x (direction U i))
  let B := ‖ClockPhaseSpace.lift 0‖ * (1 + ‖impulse h F x‖)
  have seq := ClockQuadratureTime.joint W (a := 0) (b := 0) le_rfl
    (fun m (i : ↥(S m)) => direction U i.val) k ClockPhaseSpace.operator ClockPhaseSpace.symmetric
    e X Y (C := B)
  have strongX : ∀ i t, t ∈ Icc (0:ℝ) 0 →
      Tendsto (fun m => (X m i).val t) atTop (𝓝 ((Y i).val t)) := by
    intro i t ht
    apply (((ClockPhaseSpace.lift 0).continuous.continuousAt.tendsto).comp
      (strong h sm r (direction U i))).congr'
    filter_upwards [eventually_ge_atTop N] with m hm
    simp only [X,constant,max_eq_left hm,Function.comp_apply]
  have bd : ∀ m i t, t ∈ Icc (0:ℝ) 0 → ‖(X m i).val t‖ ≤ B * ClockCutoff.ratio i.1 := by
    intro m i t _
    apply ((ClockPhaseSpace.lift 0).le_opNorm _).trans
    unfold B
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact (b _ (le_max_right m N) _).trans
      (mul_le_mul_of_nonneg_left (majorize U i) (by positivity))
  have rep : ∀ᶠ m in atTop, ∀ i j s t, s ∈ Icc (0:ℝ) 0 → t ∈ Icc (0:ℝ) 0 →
      form (ClockBoson.symplectic (Spin m)) (mode (W m) (direction U (e m i)) s)
        (mode (W m) (direction U (e m j)) t) =
      ⟪(X m (e m i)).val s,ClockPhaseSpace.operator ((X m (e m j)).val t)⟫ := by
    filter_upwards [eventually_ge_atTop N,exactPair h r U] with m hm eq i j s t hs ht
    rw [le_antisymm hs.2 hs.1,le_antisymm ht.2 ht.1]
    simp only [X,constant,max_eq_left hm,ClockPhaseSpace.pairing]
    exact eq _ _
  have iso : ∀ i j s t, s ∈ Icc (0:ℝ) 0 → t ∈ Icc (0:ℝ) 0 →
      ⟪(Y i).val s,ClockPhaseSpace.operator ((Y j).val t)⟫ = 0 := by
    intro i j _ _ _ _
    simp only [Y,constant,ClockPhaseSpace.pairing]
    rw [show symplectic 0 _ _ = 0 from null h U a i j,Complex.ofReal_zero,mul_zero]
  obtain ⟨u,hu,q⟩ := seq strongX (fun z => (lt_irrefl _ z).elim) bd
    (fun z => (lt_irrefl _ z).elim) rep iso
  refine ⟨u,hu,fun ε he => ?_⟩
  filter_upwards [q ε he] with m qm
  filter_upwards [qm] with J hj
  exact hj 0 ⟨le_rfl,le_rfl⟩

end Gravity.ClockStatic
