module
public import Gravity.ClockOperatorOrder

/-! The continuum insertions used in the bracket calculation have
representatives at every Sobolev order for each fixed probe. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockApprox
open TorusModes TorusEmbedding TorusLegendre TorusConsistency
open TorusScheme TorusTail Filter Set LegendreFlow
open scoped Topology ContDiff
variable {T : Slab} {t : ℝ}
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {X : ℕ → ℝ → E} {Y : ℕ → ℝ → F} {x : ℝ → E} {y : ℝ → F}
open ClockHamilton Realization SpinRealization TorusLimit
open scoped ComplexInnerProductSpace
attribute [local instance] InnerProductSpace.rclikeToReal
variable {s m r : ℕ} {C : Coefficients} {Z : ∀ m, ℝ → Modes m}
  {U V W : ℝ → Phase} {profile : TorusScheme.Profile} [TorusScheme.Coding profile]
open TorusDynamical (FiniteFlow)
open TorusRealization (Spectral)
variable [NormedSpace ℝ E] [NormedSpace ℝ F]
open TorusDynamical (lift)
open TorusSpacetime (Field)
open TorusCauchy (Data)
open TorusFromData (Evolution)
open TorusConcrete (model)
variable {B : ℝ} {D : Data} {R : Field}
open TorusParseval (K volume48)
open TorusParseval (Torus)
open TorusContinuous (realize)
open TorusCoefficients (average)
open ClockLocal (Jet jet)
open ClockSource (reading Background mode)
open ClockCutoff (ratio)
open MeasureTheory
variable (h : 6 ≤ s) {f : Jet → ℝ} {k : K}
open ClockSource (rate)
variable {P Q : Family} {a : K → ℝ → Phase} {d : ℕ}
open ClockSource (adm gauge)
open TorusCoefficients (order)
open HarmonicJets (Index)
open ClockLocal (cutoff)
open SpatialEnergy (Op)
variable {L : ℕ → ℝ → Op Phase} {p : ℕ → ℝ → Form} {q : ℝ → Form}
  {M : ℝ → Op Phase} {b : K → ℝ → Phase}

theorem rateOrder (wide : T.lo < T.hi) (bg : Background h T.closed U f)
    (k : K) (j d : ℕ) (ht : t ∈ T.closed) :
    smoother (2*j) (rate h j d U f k t) = smoother 2 (rate h 1 d U f k t) := by
  induction d generalizing t with
  | zero =>
    have a (p : ℕ) (m : ℕ) :
        embed 0 m (pull s m (fderiv ℝ (reading h k f) (U t))) =
          TorusModes.filter m (smoother (2*p) (rate h p 0 U f k t)) := by
      rw [← dropOrder (2*p),representLow (ClockSource.generates h bg ht p k),commute]
      rfl
    exact tendsto_nhds_unique ((filterApprox _).congr' (Eventually.of_forall fun m => (a j m).symm))
      ((filterApprox _).congr' (Eventually.of_forall fun m => (a 1 m).symm))
  | succ d ih =>
    exact unique wide ht ((smoother (2*j)).hasFDerivAt.comp_hasDerivAt t
      (ClockSource.next h bg ht j d k)) ((smoother 2).hasFDerivAt.comp_hasDerivAt t
        (ClockSource.next h bg ht 1 d k)) (fun _ ha => ih ha)

theorem smoothRate (wide : T.lo < T.hi) (bg : Background h T.closed U f)
    (k : K) (d : ℕ) (ht : t ∈ T.closed) : RegularSeed (rate h 1 d U f k t) := by
  apply RegularSeed.of_lower 2
  intro j
  exact ⟨smoother j (rate h j d U f k t),by
    rw [← TorusOrders.add,← two_mul,rateOrder h wide bg k j d ht]⟩

theorem smoothPulse (wide : T.lo < T.hi) (nz : B ≠ 0) (sol : Evolution B D T R)
    (u : Operators s C T (lift B h R) L) (i : ClockProbe.Channel) (ht : t ∈ T.closed) :
    RegularSeed (inserted h (lift B h R) B L i t) := by
  rcases i with ⟨k,(_|_),i⟩
  · exact ((smoothRate h wide (ClockSource.admBackground h nz sol i) k 0 ht).drop 1).drop 1
  have q := smoothRate (t := t) h wide (ClockSource.gaugeBackground h sol i) k
  exact (((q 0 ht).map u ht 1).sub ((q 1 ht).drop 1)).drop 1

theorem smoothClock (wide : T.lo < T.hi) (sol : Evolution B D T R)
    (i : K × Index) (ht : t ∈ T.closed) :
    RegularSeed (vertical h (lift B h R) B i t) :=
  (smoothRate h wide (ClockSource.gaugeBackground h sol i.2) i.1 0 ht).drop 2

end Gravity.ClockApprox
