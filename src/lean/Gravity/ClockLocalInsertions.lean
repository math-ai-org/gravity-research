module
public import Gravity.ClockTangentInsertion

/-! Local vectors for the ADM pulse, the clock and the time derivative
of the transported pulse. No transport operator enters their definitions. -/
noncomputable section
@[expose] public section
namespace Gravity.ClockTangent
open TorusModes TorusEmbedding TorusLegendre TorusConsistency
open TorusScheme TorusTail TorusTaylor Filter Set LegendreFlow
open scoped Topology ContDiff
variable (s : ℕ) (C : Coefficients) {U : ℝ → Phase} {T : Slab} {Z : ∀ m, ℝ → Modes m}
open TorusLimit Realization SpinRealization ClockHamilton
open scoped ComplexInnerProductSpace
attribute [local instance] InnerProductSpace.rclikeToReal
variable {profile : TorusScheme.Profile} [TorusScheme.Coding profile] {m : ℕ}
variable {k : ℕ} {x y : Phase}
open TorusDynamical TorusRealization
open TorusGradient (unit unitPos)
variable {a b c K A : ℝ} {q : ℝ → Modes m} {z : ℝ → Modes k}
variable {v : ∀ m, ℝ → Modes m}
open TorusFromData (Evolution)
open TorusSpacetime (Field)
open TorusCauchy (Data)
open TorusConcrete (model)
variable {n : ℕ} {B : ℝ} {D : Data} {X : Field}
open ClockExperiment (Path)
variable {t : ℝ} {P Q : ∀ m, Modes m → Modes m} {Y W : ℝ → Phase}
open ClockExperiment (Sources finite momentum)
open ClockProbe (Channel)
open ClockCutoff (Mode ratio)
open HarmonicJets (Index)
variable {J : ∀ m, Sources s C m (Bool × Index)}

def kick (J : ∀ m, Sources s C m (Bool × Index)) (i : Channel) (m : ℕ) :=
  source (restricted (resolution s C) m) ((J m).C i) ((J m).G i)

def rate (J : ∀ m, Sources s C m (Bool × Index)) (i : Channel) (m : ℕ) :=
  correction (restricted (resolution s C) m) ((J m).C i) ((J m).G i)

def clock (J : ∀ m, Sources s C m (Bool × Index)) (i : Mode × Index) (m : ℕ) :=
  vector ((J m).G (i.1,true,i.2))

structure Local (J : ∀ m, Sources s C m (Bool × Index)) (Z : ∀ m, ℝ → Modes m) (T : Slab)
    (Y R : Channel → ℝ → Phase) (G : Mode × Index → ℝ → Phase) : Prop where
  impulse : ∀ i, Instant Z T (kick s C J i) (Y i)
  derivative : ∀ i, Instant Z T (rate s C J i) (R i)
  vertical : ∀ i, Instant Z T (clock s C J i) (G i)
  regular : ∀ i, ContinuousOn (R i) T.closed
  size : ∃ L : ℝ, ∀ᶠ m in atTop, ∀ i t, t ∈ T.closed →
    ‖embed 0 m (kick s C J i m (Z m t))‖ ≤ L * ratio i.1 ∧
    ‖embed 0 m (rate s C J i m (Z m t))‖ ≤ L * ratio i.1

theorem backEq (sol : Path s C m (Z m) T) (P : ∀ m, Modes m → Modes m) :
    back s C Z T P m = (embed 0 m) ∘
      pulled (propagator ((resolution s C).smooth m) sol) (P m) := by
  funext t
  rw [back,dite_eq_left sol]
  rfl

theorem regularBack (sol : Path s C m (Z m) T) (i : Channel) :
    ContinuousOn (back s C Z T (rate s C J i) m) T.closed ∧
    ∀ t ∈ T.closed, HasDerivAt (back s C Z T (kick s C J i) m)
      (back s C Z T (rate s C J i) m t) t := by
  let reg := (resolution s C).smooth m
  have d {t : ℝ} (ht : t ∈ T.closed) := ClockHamilton.differentiate reg sol
    ((J m).regC i) ((J m).regG i) ht
  simp only [backEq s C sol]
  exact ⟨(embed 0 m).continuous.comp_continuousOn
    (ClockHamilton.continuousRate reg sol ((J m).regC i) ((J m).regG i)),
    fun t ht => (embed 0 m).hasFDerivAt.comp_hasDerivAt t (d ht)⟩

theorem clockBack (sol : Path s C m (Z m) T) (i : Mode × Index)
    (only : (J m).C (i.1,true,i.2) = 0) (ht : t ∈ T.closed) :
    HasDerivAt (back s C Z T (clock s C J i) m)
      (-back s C Z T (kick s C J (i.1,true,i.2)) m t) t := by
  let H := restricted (resolution s C) m
  let reg := (resolution s C).smooth m
  let G := (J m).G (i.1,true,i.2)
  have d := ((ClockHamilton.smooth ((J m).regG (i.1,true,i.2)) (sol t ht).1).differentiableAt
    one_ne_zero).hasFDerivAt.comp_hasDerivAt t (ClockHamilton.velocity sol ht)
  have a := (propagator reg sol).pull (X := vector G ∘ Z m)
    (dX := fun r => fderiv ℝ (vector G) (Z m r) (vector H (Z m r))) ht d
  have zero : vector ((J m).C (i.1,true,i.2)) (Z m t) = 0 := by simp [vector,only]
  simp only [backEq s C sol]
  convert! (embed 0 m).hasFDerivAt.comp_hasDerivAt t a using 1
  simp only [Function.comp_apply,pulled,kick,source,ClockLie.pulse,ClockLie.commutator,zero,
    zero_add,linearization,← map_neg,neg_sub]
  rfl
end Gravity.ClockTangent
