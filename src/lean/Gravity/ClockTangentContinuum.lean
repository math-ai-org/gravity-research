module
public import Gravity.ClockTangentCauchy

/-! Strong convergence from a uniformly smooth family of inserted
perturbations. Their limits and evolution are outputs. -/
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

theorem compactControl (cont : ContinuousOn U T.closed)
    (ok : ∀ t, t ∈ T.closed → U t ∈ region (system s C)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t, t ∈ T.closed → ‖hessian s C (U t)‖ ≤ K := by
  have h : ContinuousOn (fun t => hessian s C (U t)) T.closed := by
    intro t ht
    have reg : ContDiffAt ℝ ∞ (energy (system s C)) (U t) ∧ Regular (system s C) (U t) :=
      interior_subset (ok t ht)
    have grad : ContDiffAt ℝ 2 (dH s C) (U t) := reg.1.fderiv_right (by simp)
    have d : ContDiffAt ℝ 1 (hessian s C) (U t) := grad.fderiv_right (by norm_num)
    exact d.continuousAt.comp_continuousWithinAt (cont t ht)
  obtain ⟨K,hK⟩ := (isCompact_Icc (a := T.lo) (b := T.hi)).exists_bound_of_continuousOn
    (f := fun t => hessian s C (U t)) h
  exact ⟨K,(norm_nonneg (hessian s C (U 0))).trans (hK 0 T.zero),hK⟩

theorem highBound (r : ℕ) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (st : ∀ᶠ m in atTop, Stable r (linear s C (Z m)) T b c)
    (path : ∀ᶠ m in atTop, Moves s C (Z m) T (v m))
    (ha : a ∈ T.closed) (hA : 0 ≤ A)
    (start : ∀ᶠ m in atTop, ‖embed r m (v m a)‖ ≤ A) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ m in atTop, ∀ t, t ∈ T.closed → ‖embed r m (v m t)‖ ≤ L := by
  refine ⟨Real.sqrt b * A * factor b c T,by unfold factor; positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0,st,path,start] with m hm h p e
  intro t ht
  have u := forced hm hb hc (le_refl 0) h p (by intro r _; simp) ha ht
  rw [add_zero] at u
  exact u.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e
    (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))

theorem backgroundBounds (h : 6 ≤ 2*n) (nz : B ≠ 0) (sol : Evolution B D T X)
    (tr : FiniteFlow (2*n) (model B h) Z T)
    (rates : Spectral (2*n) (TorusDynamical.lift B h X) Z T) :
    let U := TorusDynamical.lift B h X
    ∃ K : ℝ, 0 ≤ K ∧ (∀ t, t ∈ T.closed → ‖hessian (2*n) (model B h) (U t)‖ ≤ K) ∧
      ∀ᶠ m in atTop, Controlled (2*n) (model B h) T U (Z m) := by
  obtain ⟨I,N,β,hi,j,u,e,_,eq⟩ := sol
  obtain ⟨J,o,k,w,fld⟩ := TorusADMOpen.extend hi j ((TorusPointwise.equivalence I X).mp u) e
  have d : TorusEuler.regular J X := fun r b y => TorusADM.chart (fld r b y)
  have l := TorusCoefficients.order h
  obtain ⟨ref,_⟩ := TorusEuler.reference B h nz o k w d
    (fun t ht => TorusWeakForm.weak l B o w d (k ht) (eq t ht))
  have ins := TorusFrozen.interiorPath _ _ nz ref
  obtain ⟨K,hK,g⟩ := compactControl _ _ ref.continuous ins
  refine ⟨K,hK,g,?_⟩
  filter_upwards [tr,close _ _ rates ref.data ref.continuous ins (2*n+1)] with m traj small
  exact fun t ht => ⟨(traj t ht).1,small t ht⟩

theorem physicalLimit (h : 6 ≤ 2*n) (nz : B ≠ 0) (sol : Evolution B D T X)
    (tr : FiniteFlow (2*n) (model B h) Z T)
    (rates : Spectral (2*n) (TorusDynamical.lift B h X) Z T)
    (path : ∀ᶠ m in atTop, Moves (2*n) (model B h) (Z m) T (v m))
    (ha : a ∈ T.closed) (start : Tendsto (fun m => embed (2*n) m (v m a)) atTop (𝓝 x))
    (hA : 0 ≤ A)
    (high : ∀ᶠ m in atTop, ‖embed (2*n+(2+loss (2*n))) m (v m a)‖ ≤ A) :
    ∃ W, TendstoUniformlyOn (fun m t => embed (2*n) m (v m t)) W atTop T.closed := by
  obtain ⟨b,c,hb,hc,st⟩ := physicalOrders h nz sol tr rates n
  obtain ⟨b',c',hb',hc',st'⟩ := physicalOrders h nz sol tr rates (n+1+(2*n+1))
  rw [show 2*(n+1+(2*n+1)) = 2*n+(2+loss (2*n)) by unfold loss; omega] at st'
  obtain ⟨L,hL,f⟩ := highBound _ _ _ hb' hc' st' path ha hA high
  obtain ⟨K,hK,g,ok⟩ := backgroundBounds h nz sol tr rates
  exact convergence _ _ hb hc hK hL g st ok path f ha start
end Gravity.ClockTangent
