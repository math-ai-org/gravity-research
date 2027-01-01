module
public import Gravity.ClockGuardOrbit
public import Gravity.ClockTestedResponses

/-! The two real symbols supplied to the spin encoder. Each channel
uses the same phase filter, followed by the nonlinear ADM chart. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockLocal
open TorusModes TorusContinuous TorusGradient
open TorusParseval (Torus volume48)
open TorusLocal (Point sample extract)
open TorusFrame (Components)
open TorusCoefficients (order)
open TorusJetDensity (base unpack)
open TorusCauchy (dx)
open TorusGraph (Slot)
open TorusADM (Spatial Split Shift space)
open TorusCoordinates (Mat)
open Set Filter Topology
open scoped Matrix.Norms.Operator Matrix ContDiff
variable {s : ℕ} (h : 6 ≤ s)
open HarmonicJets (Index Vec)
open TorusParseval (K)
open TorusCoefficients (average)
open TorusCauchyLimit (coupling)
open TorusDynamical (lift)
open TorusSpacetime (Field)
open ClockProbe (Variation test)
open ClockSlice (valid)
open MeasureTheory
variable {X : Field} {g t B : ℝ} {T : Slab}
open TorusScheme (filtered bound)
open ClockExperiment (Sources)
open Metric
attribute [local instance] InnerProductSpace.rclikeToReal
variable {m : ℕ}
open TorusEmbedding (embed)
open TorusScheme (nonexpansive)
open TorusFromData (Evolution)
open TorusCauchy (Data)
variable {D : Data} {U : ℝ → Phase} {Z : ∀ m, ℝ → Modes m}

variable {profile : TorusScheme.Profile} [TorusScheme.Coding profile]
  (L : TorusLegendre.Coefficients)
open ClockProbe (Channel)

def constraintTest (B : ℝ) (i : Channel) : Phase → ℝ :=
  if i.2.1 then 0 else C h B (i.1,i.2.2)

def clockTest (B : ℝ) (i : Channel) : Phase → ℝ :=
  if i.2.1 then G h B (i.1,i.2.2) else 0

theorem regC (nz : B ≠ 0) (i : Channel) (x : Phase) (a : valid (order h) x) :
    ContDiffAt ℝ ∞ (constraintTest h B i) x := by
  unfold constraintTest
  split
  · exact contDiffAt_const
  exact smoothBaseC h nz a _

theorem regG (B : ℝ) (i : Channel) (x : Phase) (a : valid (order h) x) :
    ContDiffAt ℝ ∞ (clockTest h B i) x := by
  unfold clockTest
  split
  · exact smoothBaseG h a _
  exact contDiffAt_const

def sources (nz : B ≠ 0) (m : ℕ) : Sources s L m (Bool × Index) where
  C i := cutoff h m (constraintTest h B i)
  G i := cutoff h m (clockTest h B i)
  regC i _ _ := Eventually.of_forall fun _ => (smooth h (regC h nz i)).contDiffAt
  regG i _ _ := Eventually.of_forall fun _ => (smooth h (regG h B i)).contDiffAt

theorem onlyG (nz : B ≠ 0) (m : ℕ) (k : K) (i : Index) :
    (sources h L nz m).C (k,true,i) = 0 := by
  funext x
  simp [sources,constraintTest,cutoff]

theorem onlyC (nz : B ≠ 0) (m : ℕ) (k : K) (i : Index) :
    (sources h L nz m).G (k,false,i) = 0 := by
  funext x
  simp [sources,clockTest,cutoff]

theorem exactAt (nz : B ≠ 0) (sol : Evolution B D T X) (flow : TorusDynamical.FiniteFlow s L Z T)
    (spec : TorusRealization.Spectral s (lift B h X) Z T) :
    ∀ᶠ m in atTop, ∀ t ∈ T.closed, ∀ i,
      (sources h L nz m).C i =ᶠ[𝓝 (Z m t)] (constraintTest h B i ∘ filtered s m) ∧
      (sources h L nz m).G i =ᶠ[𝓝 (Z m t)] (clockTest h B i ∘ filtered s m) :=
  (eventually h sol flow spec).mono fun _ hm t ht _ =>
    ⟨agrees h (hm t ht) _,agrees h (hm t ht) _⟩

end Gravity.ClockLocal
