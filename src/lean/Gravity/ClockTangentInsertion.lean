module
public import Gravity.ClockTangentInverse
public import Gravity.ClockTangentPrimitive
public import Gravity.ClockForwardLimit

/-! Transport instantaneous vectors back to preparation time. Only
their local values and bounds appear in the input estimates. -/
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
open ClockExperiment (Path)
variable {t : ℝ} {P Q : ∀ m, Modes m → Modes m} {Y W : ℝ → Phase}

def back (s : ℕ) (C : Coefficients) (Z : ∀ m, ℝ → Modes m) (T : Slab)
    (P : ∀ m, Modes m → Modes m) (m : ℕ) (t : ℝ) : Phase := by
  classical
  exact if sol : Path s C m (Z m) T then
    embed 0 m (pulled (propagator ((resolution s C).smooth m) sol) (P m) t)
  else 0

def Instant (Z : ∀ m, ℝ → Modes m) (T : Slab) (P : ∀ m, Modes m → Modes m) (Y : ℝ → Phase) :=
  ∀ t ∈ T.closed, Tendsto (fun m => embed 0 m (P m (Z m t))) atTop (𝓝 (Y t))

def transportBack (s : ℕ) (C : Coefficients) (Z : ∀ m, ℝ → Modes m) (T : Slab)
    (Y : ℝ → Phase) (t : ℝ) := evolution s C Z T 0 t (Y t) 0

variable (h : 6 ≤ 2*n) (nz : B ≠ 0) (sol : Evolution B D T X)
  (tr : FiniteFlow (2*n) (model B h) Z T)
  (rates : Spectral (2*n) (TorusDynamical.lift B h X) Z T)

include nz sol tr rates

theorem pullLimit (localLimit : Instant Z T P Y) (ht : t ∈ T.closed) :
    Tendsto (fun m => back (2*n) (model B h) Z T P m t) atTop
      (𝓝 (transportBack (2*n) (model B h) Z T Y t)) := by
  let u := fun m => P m (Z m t)
  have b := follows _ _ tr ht u
  have e := (localLimit t ht).congr' (show (fun m => embed 0 m (u m)) =ᶠ[atTop]
      (fun m => embed 0 m (follow (2*n) (model B h) Z T t u m t)) from
    b.mono (fun _ w => congrArg _ w.2.symm))
  have p := propagates h nz sol tr rates (b.mono fun _ f => f.1) ht (Nat.zero_le n) e
  refine (p.tendsto_at T.zero).congr' ?_
  filter_upwards [tr] with m l
  have k : Path (2*n) (model B h) m (Z m) T := l
  simp only [follow,back,dite_eq_left k,ClockLinearODE.Flow.between,
    ClockLinearODE.Flow.init,pulled,u]
  rfl

theorem pullBound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ m in atTop, ∀ (P : ∀ m, Modes m → Modes m) t, t ∈ T.closed →
      ‖back (2*n) (model B h) Z T P m t‖ ≤ K * ‖embed 0 m (P m (Z m t))‖ := by
  obtain ⟨K,hK,k⟩ := physicalTransport h nz sol tr rates 0
  refine ⟨K,hK,?_⟩
  filter_upwards [tr,k] with m l e P t ht
  have z : Path (2*n) (model B h) m (Z m) T := l
  rw [back,dite_eq_left z]
  exact (e (propagator ((resolution (2*n) (model B h)).smooth m) l) t ht _).2

theorem pushLimit (x : Phase) :
    TendstoUniformlyOn (fun m t => embed (2*n) m (ClockExperiment.push (2*n) (model B h)
      Z T t (smoother (2*n) x) m))
      (evolution (2*n) (model B h) Z T (2*n) 0 x) atTop T.closed := by
  have e := realizes h nz sol tr rates T.zero (le_refl n) x
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [tr,Metric.tendstoUniformlyOn_iff.mp e ε hε] with m l f t ht
  have z : Path (2*n) (model B h) m (Z m) T := l
  have q := f t ht
  have proj : project 0 m (smoother (2*n) x) = project (2*n) m x := by
    rw [projectLower,zero_add]
  simp only [packet,follow,dite_eq_left z,ClockLinearODE.Flow.between,
    ClockLinearODE.Flow.start] at q
  simp only [ClockExperiment.push,dite_eq_left z,proj]
  exact q
end Gravity.ClockTangent
