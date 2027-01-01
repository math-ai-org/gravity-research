module
public import Gravity.ClockPulseLimit

/-! The instantaneous hypotheses of the transport estimates follow
from the physical trajectory. All channels use the same cutoff. -/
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
variable {n : ℕ} {u : ℕ → K → ℝ → Phase}
open ClockExperiment (Sources)
open ClockProbe (Channel)
variable {J : ∀ m, Sources s C m (Bool × Index)} {j : Bool × Index}

def inserted (U : ℝ → Phase) (B : ℝ) (L : ℕ → ℝ → Op Phase) (i : Channel) :=
  initial h U B L i.2 i.1

def rateAt (U : ℝ → Phase) (B : ℝ) (L : ℕ → ℝ → Op Phase) (i : Channel) :=
  derivative h U B L i.2 i.1

def vertical (U : ℝ → Phase) (B : ℝ) (i : K × Index) (t : ℝ) :=
  smoother 2 (clocks h U B i.2 0 i.1 t)

theorem uniform {a b : Bool × Index → K → ℝ → Phase}
    (pairs : ∀ j, Pair s C J Z T j (a j) (b j)) :
    ∃ L : ℝ, ∀ᶠ m in atTop, ∀ i : Channel, ∀ t ∈ T.closed,
      ‖embed 0 m (ClockTangent.kick s C J i m (Z m t))‖ ≤ L * ratio i.1 ∧
      ‖embed 0 m (ClockTangent.rate s C J i m (Z m t))‖ ≤ L * ratio i.1 := by
  choose D d u using fun j => Good.bound (pairs j).1
  choose F f v using fun j => Good.bound (pairs j).2
  refine ⟨∑ j, (D j + F j),?_⟩
  filter_upwards [eventually_all.mpr u,eventually_all.mpr v] with m r z i t ht
  have l := Finset.single_le_sum (f := fun j => D j + F j)
    (fun j _ => add_nonneg (d j) (f j)) (Finset.mem_univ i.2)
  exact ⟨(r i.2 i.1 t ht).trans (mul_le_mul_of_nonneg_right
    ((le_add_of_nonneg_right (f i.2)).trans l) (weight _)),
    (z i.2 i.1 t ht).trans (mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_left (d i.2)).trans l) (weight _))⟩

theorem localLimit (wide : T.lo < T.hi) (nz : B ≠ 0) (sol : Evolution B D T R)
    (tr : FiniteFlow s (model B h) Z T) (spec : Spectral s (lift B h R) Z T)
    (u : Operators s (model B h) T (lift B h R) L)
    (ins : ∀ t ∈ T.closed, lift B h R t ∈ region (system s (model B h))) :
    let x := lift B h R
    ClockTangent.Local s (model B h) (ClockLocal.sources h (model B h) nz) Z T
      (inserted h x B L) (rateAt h x B L) (vertical h x B) := by
  obtain ⟨v,w,r⟩ := physical wide h nz sol tr spec
  have d := both h wide nz sol tr spec (action wide r u ins)
  refine ⟨fun i => Good.point (d i.2).1 i.1,fun i => Good.point (d i.2).2 i.1,?_,
    fun i => Good.cont (d i.2).2 i.1,uniform d⟩
  intro i
  obtain ⟨_,_,_,_,p,_⟩ := (physicalSources h wide nz sol tr spec i.2).2
  exact Good.point (p.down (r := 0) 2) i.1

theorem fromSolution (wide : T.lo < T.hi) (h : 6 ≤ 2*n) (nz : B ≠ 0)
    (sol : Evolution B D T R) :
    let x := lift B h R
    ∃ L, Operators (2*n) (model B h) T x L ∧
      ∀ Z, FiniteFlow (2*n) (model B h) Z T → Spectral (2*n) x Z T →
      ClockTangent.Local (2*n) (model B h) (ClockLocal.sources h (model B h) nz) Z T
        (inserted h x B L) (rateAt h x B L) (vertical h x B) := by
  obtain ⟨L,u,ins⟩ := flux h nz sol
  exact ⟨L,u,fun _ tr spec => localLimit h wide nz sol tr spec u ins⟩
end Gravity.ClockApprox
