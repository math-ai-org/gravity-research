module
public import Gravity.ClockMatrixConvergence

/-! Time derivative of the linearized generator. Differentiation of the
reference identity is performed at fixed input, before inserting the clock. -/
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
variable {n : ℕ}

def atInput (L : E →L[ℝ] F →L[ℝ] F) (x : F) : E →L[ℝ] F := L.flip x

theorem Operators.rate (u : Operators s C T U L) (wide : T.lo < T.hi)
    (v : ∀ t ∈ T.closed, HasDerivAt (fun t => TorusTaylor.hessian s C (U t)) (q t) t)
    (r m : ℕ) (t : ℝ) (ht : t ∈ T.closed) (x : Modes m) :
    embed r m (matrix s m (q t) x) =
      TorusModes.filter m (deriv (L r) t (filtered (r+1) m x)) := by
  let A := atInput (E := Form) (F := Modes m) (matrix s m) x
  let B := (TorusModes.filter m).comp (ContinuousLinearMap.apply ℝ Phase (filtered (r+1) m x))
  have e : ∀ t ∈ T.closed, embed r m (A (TorusTaylor.hessian s C (U t))) = B (L r t) :=
    fun _ h => u.law r m _ h x
  exact transfer (u := fun t => TorusTaylor.hessian s C (U t)) (p := L r)
    (v := q) (q := deriv (L r)) A (embed r m) B wide e ht (v t ht)
      ((u.time _ _ ht).differentiableAt (by simp)).hasDerivAt

def tangent (s : ℕ) (C : Coefficients) (Z : ∀ m, ℝ → Modes m) (m : ℕ) (t : ℝ) :=
  TorusTaylor.hessian s C (filtered s m (Z m t))

def prime (s : ℕ) (C : Coefficients) (Z : ∀ m, ℝ → Modes m) (m : ℕ) (t : ℝ) :=
  step (TorusTaylor.hessian s C) (filtered s m (Z m t),filtered s m (speed s C Z m t))

structure Action (s : ℕ) (C : Coefficients) (T : Slab) (Z : ∀ m, ℝ → Modes m)
    (L : ℕ → ℝ → Op Phase) : Prop where
  acts : ∀ {r P a}, Track T (r+1) P a →
    Track T r (Apply s (tangent s C Z) P) (fun k t => L r t (a k t))
  changes : ∀ {r P a}, Track T (r+1) P a →
    Track T r (Apply s (prime s C Z) P) (fun k t => deriv (L r) t (a k t))

theorem action (wide : T.lo < T.hi) (orb : Orbit s C Z T U V W)
    (u : Operators s C T U L) (ins : ∀ t ∈ T.closed, U t ∈ region (system s C)) :
    Action s C T Z L := by
  have d (t : ℝ) (ht : t ∈ T.closed) : ContDiffAt ℝ ∞ (TorusTaylor.hessian s C) (U t) :=
    (grad (ins t ht)).fderiv_right (by simp)
  have cu : ContinuousOn U T.closed := fun _ ht => (orb.velocity _ ht).continuousAt.continuousWithinAt
  have cv : ContinuousOn V T.closed := fun _ ht =>
    (orb.acceleration _ ht).continuousAt.continuousWithinAt
  have a := orb.position.smooth cu (f := TorusTaylor.hessian s C) fun t ht =>
    (d t ht).of_le (by simp)
  have b := (orb.position.prod orb.first).smooth (cu.prodMk cv)
    (f := step (TorusTaylor.hessian s C)) fun t ht => (smoothStep (d t ht)).of_le (by simp)
  constructor
  · intro r P a' h
    exact h.apply a s (M := L r)
      (fun t ht => (u.time r t ht).continuousAt.continuousWithinAt) (u.law r)
  intro r P a' h
  exact h.apply b s (M := deriv (L r))
    (fun t ht => ((u.time r t ht).derivWithin (m := 1) (by simp)).continuousAt.continuousWithinAt)
    (u.rate wide (fun t ht => chain (d t ht) (orb.velocity _ ht)) r)

theorem physicalAction (wide : T.lo < T.hi) (h : 6 ≤ 2*n) (nz : B ≠ 0)
    (sol : Evolution B D T R) (tr : FiniteFlow (2*n) (model B h) Z T)
    (spec : Spectral (2*n) (lift B h R) Z T) :
    ∃ L, Action (2*n) (model B h) T Z L := by
  obtain ⟨L,u,ins⟩ := flux h nz sol
  obtain ⟨v,w,r⟩ := physical wide h nz sol tr spec
  exact ⟨L,action wide r u ins⟩

theorem applyWithin (L : E →L[ℝ] F →L[ℝ] F) {x : ℝ → E} {y : ℝ → F} {dx : E} {dy : F}
    (d : HasDerivAt x dx t) (b : HasDerivWithinAt y dy T.closed t) :
    HasDerivWithinAt (fun a => L (x a) (y a)) (L dx (y t) + L (x t) dy) T.closed t :=
  (L.hasFDerivAt.comp_hasDerivAt t d).hasDerivWithinAt.clm_apply b

theorem Moves.act (tr : FiniteFlow s C Z T) (d : Moves T P Q) :
    Moves T (Apply s (tangent s C Z) P)
      (fun m k t => Apply s (prime s C Z) P m k t + Apply s (tangent s C Z) Q m k t) := by
  filter_upwards [tr,d] with m y b k t ht
  have c : ContDiffAt ℝ ∞ (TorusTaylor.hessian s C) (filtered s m (Z m t)) :=
    (grad (TorusScheme.inside _ _ (y t ht).1.2)).fderiv_right (by simp)
  have e : HasDerivAt (tangent s C Z m) (prime s C Z m t) t :=
    chain c ((filtered s m).hasFDerivAt.comp_hasDerivAt t (ClockHamilton.velocity y ht))
  unfold Apply
  generalize hx : matrix s m = L
  exact applyWithin (E := Form) (F := Modes m) L e (b k t ht)
end Gravity.ClockApprox
