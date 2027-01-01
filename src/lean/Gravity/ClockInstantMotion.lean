module
public import Gravity.ClockInstantWindow

/-! Uniform estimates using just the first Hamilton equation for the
orbit in phase space. There is no acceleration estimate at an instant. -/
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

variable {S : Slab} {I : Set ℝ}
namespace Initial

structure Motion (s : ℕ) (C : Coefficients) (Z : ∀ m, ℝ → Modes m) (T : Slab)
    (U V : ℝ → Phase) : Prop where
  flow : FiniteFlow s C Z T
  position : Fast T (fun m t => filtered s m (Z m t)) U
  first : Fast T (fun m t => filtered s m (speed s C Z m t)) V
  velocity : ∀ t ∈ T.closed, HasDerivAt U (V t) t
  continuous : ContinuousOn V T.closed

theorem motion (tr : FiniteFlow s C Z T) (rates : Spectral s U Z T)
    (hu : ∀ k, Bounded U T k) (hv : ∀ k, Bounded V T k)
    (du : ∀ t ∈ T.closed, HasDerivAt U (V t) t)
    (cv : ContinuousOn V T.closed) (ins : ∀ t ∈ T.closed, U t ∈ region (system s C))
    (law : ∀ t ∈ T.closed, ∀ w, symplectic s (V t) w = dH s C (U t) w) :
    Motion s C Z T U V := by
  have cu : ContinuousOn U T.closed := fun t ht => (du t ht).continuousAt.continuousWithinAt
  have p : Fast T (fun m t => filtered s m (Z m t)) U :=
    Fast.filter (Z := fun m t => embed s m (Z m t)) rates hu
  have a := p.smooth cu (f := dH s C) fun t ht => (grad (ins t ht)).of_le (by simp)
  have f (m : ℕ) (t : ℝ) (ht : t ∈ T.closed) := represent (law t ht) m
  have b := a.recover s s (A := speed s C Z) hv
    (tr.mono fun _ q t ht => actual (q t ht).1) f
  have v : Fast T (fun m t => filtered s m (speed s C Z m t)) V := b.filter hv
  exact ⟨tr,p,v,du,cv⟩

theorem physicalMotion (h : 6 ≤ s) (nz : B ≠ 0) (sol : Evolution B D T R)
    (tr : FiniteFlow s (model B h) Z T) (rates : Spectral s (lift B h R) Z T) :
    ∃ V, Motion s (model B h) Z T (lift B h R) V := by
  obtain ⟨I,N,β,hi,j,u,a,_,eq⟩ := sol
  obtain ⟨J,o,k,w,f⟩ := TorusADMOpen.extend hi j ((TorusPointwise.equivalence I R).mp u) a
  have d : TorusEuler.regular J R := fun r b y => TorusADM.chart (f r b y)
  obtain ⟨ref,_⟩ := TorusEuler.reference B h nz o k w d
    (fun t ht => TorusWeakForm.weak (TorusCoefficients.order h) B o w d (k ht) (eq t ht))
  have l : TorusRegularPath.Smooth T.closed (TorusSpacetime.state s R) :=
    fun t ht => TorusSpacetime.smoothState w s t (k ht)
  have r := TorusMomentumPath.smooth h B l (fun _ ht => TorusEuler.inside h w d (k ht))
  have v := l.direction (1,0)
  have b := r.direction (1,0)
  exact ⟨_,motion tr rates ref.data ref.speed ref.derivative (TorusRegularPath.joined v b)
    (TorusFrozen.interiorPath _ _ nz ref) (fun _ ht => finiteTests _ _ (ref.gaugeFlow _ ht))⟩

theorem Motion.act (q : Motion s C Z T U V) (u : Operators s C T U L)
    (ins : ∀ t ∈ T.closed, U t ∈ region (system s C)) {r P a} (p : Track T (r+1) P a) :
    Track T r (Apply s (tangent s C Z) P) (fun k t => L r t (a k t)) := by
  have cu : ContinuousOn U T.closed := fun _ ht => (q.velocity _ ht).continuousAt.continuousWithinAt
  have d := q.position.smooth cu (f := TorusTaylor.hessian s C) fun t ht =>
    ((grad (ins t ht)).fderiv_right (m := ∞) (by simp)).of_le (by simp)
  exact p.apply d s (M := L r)
    (fun t ht => (u.time r t ht).continuousAt.continuousWithinAt) (u.law r)

end Initial
end Gravity.ClockApprox
