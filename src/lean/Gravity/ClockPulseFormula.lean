module
public import Gravity.ClockGeneratorRate
public import Gravity.ClockLocalInsertions

/-! Evaluate the two time insertions in the finite pulse. The sign in
the second comes from differentiating inverse transport. -/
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

theorem fromWithin {g : ℝ → E} {v w : E} (wide : T.lo < T.hi) (ht : t ∈ T.closed)
    (d : HasDerivAt g v t) (e : HasDerivWithinAt g w T.closed t) : v = w := by
  rw [← d.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc wide t ht),
    e.derivWithin (uniqueDiffOn_Icc wide t ht)]

def pulse (s : ℕ) (C : Coefficients) (J : ∀ m, Sources s C m (Bool × Index))
    (Z : ∀ m, ℝ → Modes m) (j : Bool × Index) : Family :=
  fun m k t => ClockTangent.kick s C J (k,j) m (Z m t)

def correctionAt (s : ℕ) (C : Coefficients) (J : ∀ m, Sources s C m (Bool × Index))
    (Z : ∀ m, ℝ → Modes m) (j : Bool × Index) : Family :=
  fun m k t => ClockTangent.rate s C J (k,j) m (Z m t)

def clockAt (s : ℕ) (C : Coefficients) (J : ∀ m, Sources s C m (Bool × Index))
    (Z : ∀ m, ℝ → Modes m) (j : Bool × Index) : Family :=
  fun m k t => vector ((J m).G (k,j)) (Z m t)

theorem formula (wide : T.lo < T.hi) (tr : FiniteFlow s C Z T)
    (d : Moves T (clockAt s C J Z j) Q) :
    ∀ᶠ m in atTop, ∀ k t, t ∈ T.closed →
      pulse s C J Z j m k t = vector ((J m).C (k,j)) (Z m t) +
        (Apply s (tangent s C Z) (clockAt s C J Z j) m k t - Q m k t) := by
  filter_upwards [tr,d] with m y e k t ht
  have a := (y t ht).1
  have b := (ClockHamilton.smooth ((J m).regG (k,j)) a).differentiableAt one_ne_zero
  have l := fromWithin wide ht (b.hasFDerivAt.comp_hasDerivAt t (ClockHamilton.velocity y ht))
    (e k t ht)
  unfold pulse ClockTangent.kick source ClockLie.pulse ClockLie.commutator
  rw [← l,matrixAt (C := C) a]
  rfl

theorem correctionFormula (wide : T.lo < T.hi) (tr : FiniteFlow s C Z T)
    (d : Moves T (pulse s C J Z j) Q) :
    ∀ᶠ m in atTop, ∀ k t, t ∈ T.closed →
      correctionAt s C J Z j m k t = Q m k t -
        Apply s (tangent s C Z) (pulse s C J Z j) m k t := by
  filter_upwards [tr,d] with m y e k t ht
  have a := (y t ht).1
  have b := (smoothSource ((resolution s C).smooth m) ((J m).regC (k,j)) ((J m).regG (k,j))
    a).differentiableAt one_ne_zero
  have l := fromWithin wide ht (b.hasFDerivAt.comp_hasDerivAt t (ClockHamilton.velocity y ht))
    (e k t ht)
  unfold correctionAt ClockTangent.rate correction ClockLie.commutator
  rw [← l,matrixAt (C := C) a]
  rfl

theorem Moves.congr (d : Moves T P Q) {P' : Family}
    (e : ∀ᶠ m in atTop, ∀ k t, t ∈ T.closed → P' m k t = P m k t) :
    Moves T P' Q := by
  filter_upwards [d,e] with m a b k t ht
  exact (a k t ht).congr (b k) (b k t ht)

theorem Track.congr (g : Track T r P a)
    (e : ∀ᶠ m in atTop, ∀ k t, t ∈ T.closed → Q m k t = P m k t) : Track T r Q a :=
  Good.congr g (e.mono fun _ f k t ht => congrArg _ (f k t ht).symm)

def Pair (s : ℕ) (C : Coefficients) (J : ∀ m, Sources s C m (Bool × Index))
    (Z : ∀ m, ℝ → Modes m) (T : Slab) (j : Bool × Index) (a b : K → ℝ → Phase) :=
  Track T 0 (pulse s C J Z j) a ∧ Track T 0 (correctionAt s C J Z j) b

theorem pair (wide : T.lo < T.hi) (tr : FiniteFlow s C Z T) (act : Action s C T Z L)
    (e : ∀ᶠ m in atTop, ∀ k t, t ∈ T.closed → pulse s C J Z j m k t = P m k t)
    (d : Moves T P Q) (g : Track T 1 P a) (v : Track T 0 Q b) :
    Pair s C J Z T j (fun k t => smoother 1 (a k t)) (fun k t => b k t - L 0 t (a k t)) := by
  have h := g.congr e
  exact ⟨h.down (r := 0) 1,(v.sub (act.acts h)).congr (correctionFormula wide tr (d.congr e))⟩
end Gravity.ClockApprox
