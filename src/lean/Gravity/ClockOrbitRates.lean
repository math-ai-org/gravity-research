module
public import Gravity.ClockOrbitDerivative
public import Gravity.ClockUniformTangent

/-! Smooth convergence of the filtered physical orbit through its second
time derivative. The limiting acceleration is obtained by differentiating
the weak Hamilton equation against each finite test. -/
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

structure Orbit (s : ℕ) (C : Coefficients) (Z : ∀ m, ℝ → Modes m) (T : Slab)
    (U V W : ℝ → Phase) : Prop where
  flow : FiniteFlow s C Z T
  position : Fast T (fun m t => filtered s m (Z m t)) U
  first : Fast T (fun m t => filtered s m (speed s C Z m t)) V
  second : Fast T (fun m t => filtered s m (accel s C Z m t)) W
  velocity : ∀ t ∈ T.closed, HasDerivAt U (V t) t
  acceleration : ∀ t ∈ T.closed, HasDerivAt V (W t) t
  continuous : ContinuousOn W T.closed

theorem orbit (wide : T.lo < T.hi) (tr : FiniteFlow s C Z T) (rates : Spectral s U Z T)
    (hu : ∀ k, Bounded U T k) (hv : ∀ k, Bounded V T k) (hw : ∀ k, Bounded W T k)
    (du : ∀ t ∈ T.closed, HasDerivAt U (V t) t) (dv : ∀ t ∈ T.closed, HasDerivAt V (W t) t)
    (cw : ContinuousOn W T.closed) (ins : ∀ t ∈ T.closed, U t ∈ region (system s C))
    (law : ∀ t ∈ T.closed, ∀ w, symplectic s (V t) w = dH s C (U t) w) :
    Orbit s C Z T U V W := by
  have cu : ContinuousOn U T.closed := fun t ht => (du t ht).continuousAt.continuousWithinAt
  have cv : ContinuousOn V T.closed := fun t ht => (dv t ht).continuousAt.continuousWithinAt
  have p : Fast T (fun m t => filtered s m (Z m t)) U :=
    Fast.filter (Z := fun m t => embed s m (Z m t)) rates hu
  have a := p.smooth cu (f := dH s C) fun t ht => (grad (ins t ht)).of_le (by simp)
  have f (m : ℕ) (t : ℝ) (ht : t ∈ T.closed) := represent (law t ht) m
  have b := a.recover s s (A := speed s C Z) hv
    (tr.mono fun _ q t ht => actual (q t ht).1) f
  have v : Fast T (fun m t => filtered s m (speed s C Z m t)) V := b.filter hv
  have c := (p.prod v).smooth (cu.prodMk cv) (f := step (dH s C))
    fun t ht => (smoothStep (grad (ins t ht))).of_le (by simp)
  have eq (m : ℕ) (t : ℝ) (ht : t ∈ T.closed) :
      embed s m (pull s m (step (dH s C) (U t,V t))) = TorusModes.filter m (W t) :=
    unique wide ht ((embed s m).hasFDerivAt.comp_hasDerivAt t
      ((pull s m).hasFDerivAt.comp_hasDerivAt t (chain (grad (ins t ht)) (du t ht))))
      ((TorusModes.filter m).hasFDerivAt.comp_hasDerivAt t (dv t ht)) (f m)
  have w := c.recover s s (A := accel s C Z) hw
    ((finite tr).mono fun _ q t ht => (q t ht).2.2) eq
  exact ⟨tr,p,v,w.filter hw,du,dv,cw⟩

theorem physical (wide : T.lo < T.hi) (h : 6 ≤ s) (nz : B ≠ 0) (sol : Evolution B D T R)
    (tr : FiniteFlow s (model B h) Z T) (rates : Spectral s (lift B h R) Z T) :
    ∃ V W, Orbit s (model B h) Z T (lift B h R) V W := by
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
  have p := v.direction (1,0)
  have q := b.direction (1,0)
  exact ⟨_,_,orbit wide tr rates ref.data ref.speed (TorusRegularPath.bounded p q)
    ref.derivative (fun _ ht => TorusRegularPath.derivative v b ht) (TorusRegularPath.joined p q)
    (TorusFrozen.interiorPath _ _ nz ref) (fun _ ht => finiteTests _ _ (ref.gaugeFlow _ ht))⟩
end Gravity.ClockApprox
