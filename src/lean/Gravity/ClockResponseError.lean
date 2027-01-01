module
public import Gravity.ClockWeightedLimit

/-! Filtering the continuum response is exact at the reference orbit.
A rapid perturbation of the field derivative contributes a uniformly
small multiple of the mode weight. -/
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
abbrev Family := ∀ m, K → ℝ → Modes m
variable {P Q : Family} {a : K → ℝ → Phase} {d : ℕ}

def Track (T : Slab) (r : ℕ) (P : Family) (a : K → ℝ → Phase) :=
  Good T (fun m k t => embed r m (P m k t)) a

def packet (s m : ℕ) (k : K) := (pull s m).comp (test k)

def Sent (s r : ℕ) (T : Slab) (p : ℝ → Response) (a : K → ℝ → Phase) :=
  ∀ m k t, t ∈ T.closed → embed r m (packet s m k (p t)) = TorusModes.filter m (a k t)

theorem transmit (bg : Background h T.closed U f) :
    Sent s 2 T (fun t => response h f (U t)) (rate h 1 0 U f) := by
  intro m k t ht
  change embed 2 m (pull s m (test k (response h f (U t)))) = _
  rw [← differential h (bg.density t ht).self_of_nhds]
  exact representLow (ClockSource.generates h bg ht 1 k) m

theorem transfer {u v : ℝ → E} {p q : ℝ → F} (L : E →L[ℝ] Modes m) (N : Modes m →L[ℝ] Phase)
    (M : F →L[ℝ] Phase) (wide : T.lo < T.hi)
    (eq : ∀ t ∈ T.closed, N (L (u t)) = M (p t))
    (ht : t ∈ T.closed) (a : HasDerivAt u (v t) t) (b : HasDerivAt p (q t) t) :
    N (L (v t)) = M (q t) :=
  unique wide ht (N.hasFDerivAt.comp_hasDerivAt t (L.hasFDerivAt.comp_hasDerivAt t a)) (M.hasFDerivAt.comp_hasDerivAt t b) eq

theorem Sent.next {p q : ℝ → Response} {b : K → ℝ → Phase} (wide : T.lo < T.hi)
    (e : Sent s r T p a) (da : ∀ k t, t ∈ T.closed → HasDerivAt (a k) (b k t) t)
    (v : ∀ t ∈ T.closed, HasDerivAt p (q t) t) :
    Sent s r T q b := by
  intro m k t ht
  generalize hx : packet s m k = L
  have e' := e m k
  rw [hx] at e'
  exact transfer (u := p) (p := a k) (v := q) (q := b k) L (embed r m)
    (TorusModes.filter m) wide e' ht (v t ht) (da k t ht)

theorem modelLimit (bg : Background h T.closed U f) (d : ℕ) :
    Good T (fun m k t => TorusModes.filter m (rate h 1 d U f k t)) (rate h 1 d U f) := by
  obtain ⟨A,hA,b⟩ := ClockSource.uniform h bg 1 d
  refine ⟨fun _ _ _ => filterApprox _,fun k _ ht =>
    (ClockSource.next h bg ht 1 d k).continuousAt.continuousWithinAt,A,hA,?_⟩
  refine Eventually.of_forall fun m k t ht => ?_
  rw [← ClockSource.size]
  exact ((TorusModes.filter m).le_of_opNorm_le (filterOp m) _).trans
    (by rw [one_mul]; exact b k t ht)

theorem error (s r m : ℕ) (k : K) (p : Response) :
    ‖embed r m (packet s m k p)‖ ≤ cost (r+s+1) m * scale * ‖p‖ * ratio k := by
  refine (costBound s r m (test k p)).trans
    ((mul_le_mul_of_nonneg_left (size k p) (mul_nonneg (costPos _ _) (costPos _ _))).trans_eq ?_)
  unfold cost
  rw [← pow_add,show r+1+(s+1) = r+s+1+1 by omega]
  ring

theorem track {p : ℝ → Response} {q : ℕ → ℝ → Response} (bg : Background h T.closed U f)
    (e : Sent s 2 T p (rate h 1 d U f)) (fast : Fast T q p)
    (id : ∀ᶠ m in atTop, ∀ k t, t ∈ T.closed → P m k t = packet s m k (q m t)) :
    Track T 2 P (rate h 1 d U f) := by
  apply (modelLimit h bg d).approx
  intro ε he
  filter_upwards [id,fast.priced (2+s+1) scale (by unfold scale; positivity) he]
    with m a b k t ht
  rw [a k t ht,← e m k t ht,← map_sub,← map_sub]
  exact (error _ _ _ _ _).trans (mul_le_mul_of_nonneg_right (b t ht) (weight _))

end Gravity.ClockApprox
