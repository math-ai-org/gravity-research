module
public import Gravity.ClockPulseFormula

/-! Limiting insertions of the constraint and clock. The rate contains
the derivative of the Hessian, two terms involving the first derivative
of the clock vector, and the second derivative of the clock vector. -/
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

def front (L : ℕ → ℝ → Op Phase) (u : ℕ → K → ℝ → Phase) (k : K) (t : ℝ) :=
  L 1 t (u 0 k t) - smoother 1 (u 1 k t)

def change (L : ℕ → ℝ → Op Phase) (u : ℕ → K → ℝ → Phase) (k : K) (t : ℝ) :=
  deriv (L 0) t (smoother 1 (u 0 k t)) + L 0 t (smoother 1 (u 1 k t)) -
    smoother 2 (u 2 k t) - L 0 t (front L u k t)

theorem clockPair (wide : T.lo < T.hi) (tr : FiniteFlow s C Z T) (act : Action s C T Z L)
    (c : ∀ m k, (J m).C (k,j) = 0)
    (g : Twice T (clockAt s C J Z j) u) :
    Pair s C J Z T j (fun k t => smoother 1 (front L u k t)) (change L u) := by
  obtain ⟨Q,W,d,e,p,q,w⟩ := g
  have a := d.act tr
  have dp := act.changes (p.down (r := 1) 1)
  have dq := act.acts (q.down (r := 1) 1)
  refine pair wide tr act ?_ ?_ ((act.acts p).sub (q.down (r := 1) 1))
    ((dp.add dq).sub (w.down (r := 0) 2))
  · filter_upwards [formula wide tr d] with m l k t ht
    rw [l k t ht,c]
    simp [vector]
  filter_upwards [a,e] with m f g k t ht
  exact (f k t ht).sub (g k t ht)

theorem admPair (wide : T.lo < T.hi) (tr : FiniteFlow s C Z T) (act : Action s C T Z L)
    (g : ∀ m k, (J m).G (k,j) = 0)
    (c : Twice T (fun m k t => vector ((J m).C (k,j)) (Z m t)) u) :
    Pair s C J Z T j (fun k t => smoother 1 (smoother 1 (u 0 k t)))
      (fun k t => smoother 2 (u 1 k t) - L 0 t (smoother 1 (u 0 k t))) := by
  obtain ⟨Q,W,d,_,p,q,_⟩ := c
  refine pair wide tr act ?_ d (p.down (r := 1) 1) (q.down (r := 0) 2)
  exact Eventually.of_forall fun m k t _ => by
    have z : vector (0 : Modes m → ℝ) = 0 := by funext x; simp [vector]
    simp [pulse,ClockTangent.kick,source,ClockLie.pulse,ClockLie.commutator,g,z]

def inputs (U : ℝ → Phase) (B : ℝ) (i : Index) (d : ℕ) := rate h 1 d U (adm B i)
def clocks (U : ℝ → Phase) (B : ℝ) (i : Index) (d : ℕ) := rate h 1 d U (gauge B i)

def initial (U : ℝ → Phase) (B : ℝ) (L : ℕ → ℝ → Op Phase) (j : Bool × Index) (k : K) (t : ℝ) :=
  if j.1 then smoother 1 (front L (clocks h U B j.2) k t)
  else smoother 1 (smoother 1 (inputs h U B j.2 0 k t))

def derivative (U : ℝ → Phase) (B : ℝ) (L : ℕ → ℝ → Op Phase) (j : Bool × Index) (k : K) (t : ℝ) :=
  if j.1 then change L (clocks h U B j.2) k t
  else smoother 2 (inputs h U B j.2 1 k t) - L 0 t (smoother 1 (inputs h U B j.2 0 k t))

theorem both (wide : T.lo < T.hi) (nz : B ≠ 0) (sol : Evolution B D T R)
    (tr : FiniteFlow s (model B h) Z T) (spec : Spectral s (lift B h R) Z T)
    (act : Action s (model B h) T Z L) (j : Bool × Index) :
    let U := lift B h R
    Pair s (model B h) (ClockLocal.sources h (model B h) nz) Z T j
      (initial h U B L j) (derivative h U B L j) := by
  rcases j with ⟨(_|_),i⟩
  · exact admPair wide tr act (fun m k => ClockLocal.onlyC h _ nz m k i)
      (u := inputs h (lift B h R) B i) (physicalSources h wide nz sol tr spec i).1
  exact clockPair wide tr act (fun m k => ClockLocal.onlyG h _ nz m k i)
    (u := clocks h (lift B h R) B i) (physicalSources h wide nz sol tr spec i).2

end Gravity.ClockApprox
