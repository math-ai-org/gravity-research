module
public import Gravity.ClockPullDual
public import Gravity.TorusDynamical

/-! Time differentiation on the entire closed slab, including both ends.
Equality of curves on a singleton would not suffice. -/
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

theorem unique {v w : E} {z : ℝ → E} (wide : T.lo < T.hi) (ht : t ∈ T.closed)
    (d : HasDerivAt x v t) (e : HasDerivAt z w t) (eq : ∀ a ∈ T.closed, x a = z a) :
    v = w := by
  have f : HasDerivWithinAt x w T.closed t := e.hasDerivWithinAt.congr eq (eq t ht)
  rw [← d.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc wide t ht),
    f.derivWithin (uniqueDiffOn_Icc wide t ht)]

def step (f : E → F) (z : E × E) := fderiv ℝ f z.1 z.2

theorem smoothStep {f : E → F} {a b : E} (h : ContDiffAt ℝ ∞ f a) :
    ContDiffAt ℝ ∞ (step f) (a,b) :=
  ((h.fderiv_right (m := ∞) (by simp)).comp (a,b) contDiffAt_fst).clm_apply contDiffAt_snd

theorem chain {v : E} {f : E → F} (h : ContDiffAt ℝ ∞ f (x t))
    (d : HasDerivAt x v t) : HasDerivAt (fun a => f (x a)) (step f (x t,v)) t :=
  (h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t d

theorem Fast.recover {P : ℕ → ℝ → Cotangent} {p : ℝ → Cotangent}
    {A : ∀ m, ℝ → Modes m} (h : Fast T P p) (s r : ℕ) (high : ∀ k, Bounded U T k)
    (left : ∀ᶠ m in atTop, ∀ t ∈ T.closed, A m t = pull s m (P m t))
    (right : ∀ m t, t ∈ T.closed → embed r m (pull s m (p t)) = TorusModes.filter m (U t)) :
    Fast T (fun m t => embed r m (A m t)) U := by
  have identity : Fast T (fun _ => U) U := fun _ _ =>
    ⟨0,le_rfl,Eventually.of_forall fun _ _ _ => by simp⟩
  intro k hk
  obtain ⟨K,hK,g⟩ := h.pullback s r k hk
  obtain ⟨L,hL,e⟩ := identity.filter high k hk
  refine ⟨K+L,by positivity,?_⟩
  filter_upwards [g,e,left] with m a b c t ht
  rw [add_div,c t ht]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (TorusModes.filter m (U t)) _).trans
    (add_le_add ?_ (b t ht))
  simpa only [sub_zero,right m t ht] using a t ht

theorem grad {z : Phase} (hz : z ∈ region (system s C)) :
    ContDiffAt ℝ ∞ (dH s C) z := by
  have reg : ContDiffAt ℝ ∞ (energy (system s C)) z ∧ Regular (system s C) z :=
    interior_subset hz
  exact reg.1.fderiv_right (by simp)

theorem actual {z : Modes m} (hz : z ∈ domain (system s C) s m) :
    vector (restricted (resolution s C) m) z = pull s m (dH s C (filtered s m z)) := by
  let P := filtered s m
  let E := energy (system s C)
  have reg : ContDiffAt ℝ ∞ E (P z) ∧ Regular (system s C) (P z) :=
    interior_subset (TorusScheme.inside _ _ hz.2)
  change sharp m (fderiv ℝ (E ∘ P) z) = _
  rw [((reg.1.differentiableAt (by simp)).hasFDerivAt.comp z P.hasFDerivAt).fderiv]
  rfl

def speed (s : ℕ) (C : Coefficients) (Z : ∀ m, ℝ → Modes m) (m : ℕ) (t : ℝ) :=
  vector (restricted (resolution s C) m) (Z m t)

def accel (s : ℕ) (C : Coefficients) (Z : ∀ m, ℝ → Modes m) (m : ℕ) (t : ℝ) :=
  fderiv ℝ (vector (restricted (resolution s C) m)) (Z m t) (speed s C Z m t)

theorem finite (tr : FiniteFlow s C Z T) :
    ∀ᶠ m in atTop, ∀ t ∈ T.closed, HasDerivAt (Z m) (speed s C Z m t) t ∧
      HasDerivAt (speed s C Z m) (accel s C Z m t) t ∧
      accel s C Z m t = pull s m (step (dH s C)
        (filtered s m (Z m t),filtered s m (speed s C Z m t))) := by
  filter_upwards [tr] with m q t ht
  have d := ClockHamilton.velocity q ht
  have a := (q t ht).1
  refine ⟨d,((ClockHamilton.smooth ((resolution s C).smooth m) a).differentiableAt
    one_ne_zero).hasFDerivAt.comp_hasDerivAt t d,identifies fun w => ?_⟩
  exact ClockTangent.restrictedForm s C a _ _
end Gravity.ClockApprox
