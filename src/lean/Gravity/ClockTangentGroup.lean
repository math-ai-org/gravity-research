module
public import Gravity.ClockTangentEvolution

/-! The two-time cocycle and preservation of the symplectic form in
the strong limit. Neither is an additional continuum postulate. -/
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
variable {r : ℕ} {u : ∀ m, Modes m} {w : ∀ m, ℝ → Modes m}
variable {t l : ℝ} {p : ℕ}
  (h : 6 ≤ 2*n) (nz : B ≠ 0) (sol : Evolution B D T X)
  (tr : FiniteFlow (2*n) (model B h) Z T)
  (rates : Spectral (2*n) (TorusDynamical.lift B h X) Z T)

def packet (s : ℕ) (C : Coefficients) (Z : ∀ m, ℝ → Modes m) (T : Slab)
    (r : ℕ) (a : ℝ) (x : Phase) :=
  follow s C Z T a (fun m => project r m x)

include nz sol tr rates

theorem realizes (ha : a ∈ T.closed) (hp : p ≤ n) (x : Phase) :
    TendstoUniformlyOn (fun m t => embed (2*p) m (packet (2*n) (model B h) Z T (2*p) a x m t))
      (evolution (2*n) (model B h) Z T (2*p) a x) atTop T.closed :=
  propagates h nz sol tr rates
    ((follows _ _ tr ha _).mono fun _ e => e.1) ha hp (projected _ _ tr ha _ x)

theorem identity (ha : a ∈ T.closed) (hp : p ≤ n) (x : Phase) :
    evolution (2*n) (model B h) Z T (2*p) a x a = x :=
  tendsto_nhds_unique ((realizes h nz sol tr rates ha hp x).tendsto_at ha)
    (projected _ _ tr ha _ x)

theorem cocycle (ha : a ∈ T.closed) (ht : t ∈ T.closed) (hl : l ∈ T.closed)
    (hp : p ≤ n) (x : Phase) :
    let E := evolution (2*n) (model B h) Z T (2*p)
    E t (E a x t) l = E a x l := by
  obtain ⟨b,c,hb,hc,st⟩ := physicalOrders h nz sol tr rates p
  have f := realizes h nz sol tr rates ha hp x
  exact identifies _ _ tr hb hc st ((follows _ _ tr ha (fun m => project (2*p) m x)).mono
    fun _ e => e.1) ht (f.tendsto_at ht) hl (f.tendsto_at hl)

theorem reverse (ha : a ∈ T.closed) (ht : t ∈ T.closed) (hp : p ≤ n) (x : Phase) :
    let E := evolution (2*n) (model B h) Z T (2*p)
    E t (E a x t) a = x :=
  (cocycle h nz sol tr rates ha ht ha hp x).trans (identity h nz sol tr rates ha hp x)

theorem canonical (ha : a ∈ T.closed) (ht : t ∈ T.closed) (hp : p ≤ n) (x y : Phase) :
    let E := evolution (2*n) (model B h) Z T (2*p)
    symplectic (2*p) (E a x t) (E a y t) = symplectic (2*p) x y := by
  have cont : Continuous (fun z : Phase × Phase => symplectic (2*p) z.1 z.2) := by fun_prop
  have lim (t : ℝ) (ht : t ∈ T.closed) :=
    cont.continuousAt.tendsto.comp
      (((realizes h nz sol tr rates ha hp x).tendsto_at ht).prodMk_nhds
        ((realizes h nz sol tr rates ha hp y).tendsto_at ht))
  have init := lim a ha
  rw [identity h nz sol tr rates ha hp,identity h nz sol tr rates ha hp] at init
  refine tendsto_nhds_unique (lim t ht) (init.congr' ?_)
  filter_upwards [tr] with m e
  let C := model B h
  let reg := (resolution (2*n) C).smooth m
  let F := propagator reg e
  let u := F.back a (project (2*p) m x)
  let v := F.back a (project (2*p) m y)
  simp only [Function.comp_apply,form,packet,follow,dite_eq_left e,ClockLinearODE.Flow.between]
  exact (ClockHamilton.conserved reg e u v ha).trans (ClockHamilton.conserved reg e u v ht).symm
end Gravity.ClockTangent
