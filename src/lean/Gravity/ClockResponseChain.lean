module
public import Gravity.ClockResponseError

/-! The first two derivatives of the unsmeared coefficient are taken
along the same Hamiltonian orbit. The acceleration term enters through
the derivative of the pair (position, velocity). -/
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

structure Slope (T : Slab) (p p' : ℕ → ℝ → Response) (q q' : ℝ → Response) : Prop where
  cut : ∀ᶠ m in atTop, ∀ t ∈ T.closed, HasDerivAt (p m) (p' m t) t
  full : ∀ t ∈ T.closed, HasDerivAt q (q' t) t

theorem series (orb : Orbit s C Z T U V W) (bg : Background h T.closed U f)
    (ok : ∀ᶠ m in atTop, ∀ t ∈ T.closed, ∀ z,
      ContDiffAt ℝ ∞ f (jet h (filtered s m (Z m t)) z)) :
    let p := fun m t => response h f (filtered s m (Z m t))
    let q := fun t => response h f (U t)
    ∃ p' p'' q' q'', Fast T p q ∧ Fast T p' q' ∧ Fast T p'' q'' ∧
      Slope T p p' q q' ∧ Slope T p' p'' q' q'' := by
  intro p q
  let L := response h f
  let x := fun m t => filtered s m (Z m t)
  let y := fun m t => filtered s m (speed s C Z m t)
  let z := fun m t => filtered s m (accel s C Z m t)
  let v := fun m t => (x m t,y m t)
  let w := fun m t => (y m t,z m t)
  let u := fun t => (U t,V t)
  let b := fun t => (V t,W t)
  have cu : ContinuousOn U T.closed := fun _ ht => (orb.velocity _ ht).continuousAt.continuousWithinAt
  have cv : ContinuousOn V T.closed := fun _ ht =>
    (orb.acceleration _ ht).continuousAt.continuousWithinAt
  have d (t : ℝ) (ht : t ∈ T.closed) : ContDiffAt ℝ ∞ L (U t) :=
    (regular h (bg.density t ht).self_of_nhds).2
  have g (t : ℝ) (ht : t ∈ T.closed) : ContDiffAt ℝ ∞ (step L) (u t) := smoothStep (d t ht)
  have a (t : ℝ) (ht : t ∈ T.closed) : HasDerivAt u (b t) t :=
    (orb.velocity t ht).prodMk (orb.acceleration t ht)
  have fin : ∀ᶠ m in atTop, ∀ t ∈ T.closed, ContDiffAt ℝ ∞ L (x m t) ∧
      HasDerivAt (x m) (y m t) t ∧ HasDerivAt (v m) (w m t) t := by
    filter_upwards [finite orb.flow,ok] with m r l t ht
    have e := (filtered s m).hasFDerivAt.comp_hasDerivAt t (r t ht).1
    exact ⟨(regular h (l t ht)).2,e,e.prodMk
      ((filtered s m).hasFDerivAt.comp_hasDerivAt t (r t ht).2.1)⟩
  refine ⟨(fun m t => step L (v m t)),(fun m t => step (step L) (v m t,w m t)),
    (fun t => step L (u t)),(fun t => step (step L) (u t,b t)),?_,?_,?_,
    ⟨?_,fun t ht => chain (d t ht) (orb.velocity t ht)⟩,
    ⟨?_,fun t ht => chain (g t ht) (a t ht)⟩⟩
  · exact orb.position.smooth cu (f := L) fun t ht => (d t ht).of_le (by simp)
  · exact (orb.position.prod orb.first).smooth (cu.prodMk cv) (f := step L)
      fun t ht => (g t ht).of_le (by simp)
  · exact ((orb.position.prod orb.first).prod (orb.first.prod orb.second)).smooth
      ((cu.prodMk cv).prodMk (cv.prodMk orb.continuous)) (f := step (step L))
      fun t ht => (smoothStep (g t ht)).of_le (by simp)
  · filter_upwards [fin] with m e t ht
    exact chain (e t ht).1 (e t ht).2.1
  filter_upwards [fin] with m e t ht
  exact chain (show ContDiffAt ℝ ∞ (step L) (v m t) from smoothStep (e t ht).1) (e t ht).2.2

def Moves (T : Slab) (P Q : Family) :=
  ∀ᶠ m in atTop, ∀ k t, t ∈ T.closed → HasDerivWithinAt (P m k) (Q m k t) T.closed t

def packets (s : ℕ) (q : ℕ → ℝ → Response) : Family :=
  fun m k t => packet s m k (q m t)

theorem Slope.moves {p p' : ℕ → ℝ → Response} {q q' : ℝ → Response}
    (d : Slope T p p' q q') (s : ℕ)
    (eq : ∀ᶠ m in atTop, ∀ k t, t ∈ T.closed → P m k t = packet s m k (p m t)) :
    Moves T P (packets s p') := by
  filter_upwards [d.cut,eq] with m e g k t ht
  exact ((packet s m k).hasFDerivAt.comp_hasDerivAt t (e t ht)).hasDerivWithinAt.congr
    (g k) (g k t ht)

end Gravity.ClockApprox
