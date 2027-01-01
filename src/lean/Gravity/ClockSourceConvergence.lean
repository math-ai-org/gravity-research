module
public import Gravity.ClockResponseChain

/-! Convergence of the inserted vectors and their first two derivatives
along the finite trajectory, with the actual smooth domain cutoff. -/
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

def raw (f : Jet → ℝ) (Z : ∀ m, ℝ → Modes m) : Family :=
  fun m k t => vector (ClockLocal.cutoff h m (reading h k f)) (Z m t)

theorem plateau (reg : ∀ x, ClockSlice.valid (order h) x → ∀ z, ContDiffAt ℝ ∞ f (jet h x z))
    {z : Modes m} (hz : z ∈ ClockLocal.plateau h m) (k : K) :
    vector (ClockLocal.cutoff h m (reading h k f)) z =
      packet s m k (response h f (filtered s m z)) := by
  have g := reg _ (ClockLocal.inside h hz.2)
  have e := ClockLocal.agrees h hz (reading h k f)
  have d : DifferentiableAt ℝ (reading h k f) (filtered s m z) :=
    (smear k).differentiableAt.comp _ ((regular h g).1.differentiableAt (by simp))
  rw [vector,e.fderiv_eq,(d.hasFDerivAt.comp z (filtered s m).hasFDerivAt).fderiv,
    differential h g]
  rfl

def Twice (T : Slab) (P : Family) (a : ℕ → K → ℝ → Phase) :=
  ∃ Q R : Family, Moves T P Q ∧ Moves T Q R ∧
    Track T 2 P (a 0) ∧ Track T 2 Q (a 1) ∧ Track T 2 R (a 2)

theorem sourceLimit (wide : T.lo < T.hi) (orb : Orbit s C Z T U V W)
    (bg : Background h T.closed U f)
    (reg : ∀ x, ClockSlice.valid (order h) x → ∀ z, ContDiffAt ℝ ∞ f (jet h x z))
    (ok : ∀ᶠ m in atTop, ∀ t ∈ T.closed, Z m t ∈ ClockLocal.plateau h m) :
    Twice T (raw h f Z) (fun d => rate h 1 d U f) := by
  obtain ⟨p,q,a,b,d₀,d₁,d₂,v,w⟩ := series h orb bg
    (ok.mono fun _ e t ht => reg _ (ClockLocal.inside h (e t ht).2))
  have e₀ := transmit h bg
  have e₁ : Sent s 2 T a (rate h 1 1 U f) := e₀.next wide
    (fun k _ ht => ClockSource.next h bg ht 1 0 k) v.full
  have e₂ : Sent s 2 T b (rate h 1 2 U f) := e₁.next wide
    (fun k _ ht => ClockSource.next h bg ht 1 1 k) w.full
  have l : ∀ᶠ m in atTop, ∀ k t, t ∈ T.closed →
      raw h f Z m k t = packet s m k (response h f (filtered s m (Z m t))) :=
    ok.mono fun _ e k t ht => plateau h reg (e t ht) k
  exact ⟨packets s p,packets s q,v.moves s l,
    w.moves s (Eventually.of_forall fun _ _ _ _ => rfl),track h bg e₀ d₀ l,
    track h bg e₁ d₁ (Eventually.of_forall fun _ _ _ _ => rfl),
    track h bg e₂ d₂ (Eventually.of_forall fun _ _ _ _ => rfl)⟩

theorem physicalSources (wide : T.lo < T.hi) (nz : B ≠ 0) (sol : Evolution B D T R)
    (tr : FiniteFlow s (model B h) Z T) (spec : Spectral s (lift B h R) Z T) (i : Index) :
    let u := lift B h R
    Twice T (raw h (adm B i) Z) (fun d => rate h 1 d u (adm B i)) ∧
    Twice T (raw h (gauge B i) Z) (fun d => rate h 1 d u (gauge B i)) := by
  obtain ⟨v,w,r⟩ := physical wide h nz sol tr spec
  have o := ClockLocal.eventually h sol tr spec
  refine ⟨sourceLimit h wide r (ClockSource.admBackground h nz sol i)
    (fun _ l z => ClockLocal.smoothDensity h nz l (0,i) z) o,
    sourceLimit h wide r (ClockSource.gaugeBackground h sol i) ?_ o⟩
  intro y hy z
  obtain ⟨_,_,a⟩ := ClockLocal.splitAt h hy z
  have c : ContDiff ℝ ∞ (fun y : Jet => y none) := by fun_prop
  exact (ClockLocal.smoothClock a B (ClockLocal.unit i)).comp (jet h y z) c.contDiffAt

end Gravity.ClockApprox
