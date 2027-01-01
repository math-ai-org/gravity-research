module
public import Gravity.ClockTangentGroup

/-! Continuous pullback of time-dependent insertions. -/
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

include nz sol tr rates

theorem timeContinuous (ha : a ∈ T.closed) (hp : p ≤ n) (x : Phase) :
    ContinuousOn (evolution (2*n) (model B h) Z T (2*p) a x) T.closed := by
  apply (realizes h nz sol tr rates ha hp x).continuousOn
  apply Eventually.frequently
  filter_upwards [follows _ _ tr ha (fun m => project (2*p) m x)] with m e
  exact fun t ht => ((embed _ _).continuous.continuousAt.comp
    (e.1 t ht).continuousAt).continuousWithinAt

theorem uniformDependence (hp : p ≤ n) :
    let E := evolution (2*n) (model B h) Z T (2*p)
    ∃ F : ℝ, 0 ≤ F ∧ ∀ a, a ∈ T.closed → ∀ t, t ∈ T.closed → ∀ x y,
      dist (E a x t) (E a y t) ≤ F * dist x y := by
  obtain ⟨b,c,hb,hc,st⟩ := physicalOrders h nz sol tr rates p
  let F := Real.sqrt b * factor b c T
  refine ⟨F,by unfold F factor; positivity,?_⟩
  intro a ha t ht x y
  refine le_of_tendsto_of_tendsto
    (((realizes h nz sol tr rates ha hp x).tendsto_at ht).dist
      ((realizes h nz sol tr rates ha hp y).tendsto_at ht))
    (((projected _ _ tr ha (2*p) x).dist (projected _ _ tr ha (2*p) y)).const_mul F) ?_
  filter_upwards [eventually_gt_atTop 0,st,follows _ _ tr ha (fun m => project (2*p) m x),
    follows _ _ tr ha (fun m => project (2*p) m y)] with m hm e f g
  exact dependence _ _ hm hb hc e f.1 g.1 ha ht

theorem pullContinuous (hp : p ≤ n) {Y : ℝ → Phase} (cont : ContinuousOn Y T.closed) :
    ContinuousOn (fun t => evolution (2*n) (model B h) Z T (2*p) t (Y t) 0) T.closed := by
  let E := evolution (2*n) (model B h) Z T (2*p)
  obtain ⟨F,_,dep⟩ := uniformDependence h nz sol tr rates hp
  intro a ha
  have u := (timeContinuous h nz sol tr rates ha hp (Y a)) a ha
  have k := ((cont a ha).tendsto.dist u.tendsto).const_mul F
  rw [identity h nz sol tr rates ha hp,dist_self,mul_zero] at k
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds k
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have b := dep t ht 0 T.zero (Y t) (E a (Y a) t)
  have law : E t (E a (Y a) t) 0 = E a (Y a) 0 := cocycle h nz sol tr rates ha ht T.zero hp _
  change dist (E t (Y t) 0) (E t (E a (Y a) t) 0) ≤ _ at b
  rw [law] at b
  exact b
end Gravity.ClockTangent
