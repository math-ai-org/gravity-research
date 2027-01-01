module
public import Gravity.ClockTangentDensity

/-! The limiting propagator is determined by the insertion time and
the limiting perturbation. It is independent of how the latter was
projected onto the resolved bands. -/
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

def evolution (s : ℕ) (C : Coefficients) (Z : ∀ m, ℝ → Modes m) (T : Slab)
    (r : ℕ) (a : ℝ) (x : Phase) (t : ℝ) :=
  limUnder atTop (fun m => embed r m (follow s C Z T a (fun l => project r l x) m t))

theorem projected (tr : FiniteFlow s C Z T) (ha : a ∈ T.closed) (r : ℕ) (x : Phase) :
    Tendsto (fun m => embed r m (follow s C Z T a (fun l => project r l x) m a)) atTop (𝓝 x) := by
  refine (hardApprox x).congr' ?_
  filter_upwards [follows _ _ tr ha (fun l => project r l x)] with m e
  rw [e.2,partialSum]

theorem sameLimit (hb : 0 ≤ b) (hc : 0 ≤ c)
    (st : ∀ᶠ m in atTop, Stable r (linear s C (Z m)) T b c)
    (dv : ∀ᶠ m in atTop, Moves s C (Z m) T (v m))
    (dw : ∀ᶠ m in atTop, Moves s C (Z m) T (w m))
    (ha : a ∈ T.closed)
    (p : Tendsto (fun m => embed r m (v m a)) atTop (𝓝 x))
    (q : Tendsto (fun m => embed r m (w m a)) atTop (𝓝 x))
    {t : ℝ} (ht : t ∈ T.closed)
    (l : Tendsto (fun m => embed r m (v m t)) atTop (𝓝 y)) :
    Tendsto (fun m => embed r m (w m t)) atTop (𝓝 y) := by
  have lim := ((q.dist p).const_mul (Real.sqrt b * factor b c T)).add
    (tendsto_iff_dist_tendsto_zero.mp l)
  rw [dist_self,mul_zero,zero_add] at lim
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (Eventually.of_forall fun _ => dist_nonneg)
  filter_upwards [eventually_gt_atTop 0,st,dv,dw] with m hm e f g
  exact (dist_triangle _ (embed r m (v m t)) _).trans
    (add_le_add (dependence _ _ hm hb hc e g f ha ht) le_rfl)

theorem identifies (tr : FiniteFlow s C Z T) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (st : ∀ᶠ m in atTop, Stable r (linear s C (Z m)) T b c)
    (dv : ∀ᶠ m in atTop, Moves s C (Z m) T (v m))
    (ha : a ∈ T.closed)
    (p : Tendsto (fun m => embed r m (v m a)) atTop (𝓝 x))
    {t : ℝ} (ht : t ∈ T.closed)
    (l : Tendsto (fun m => embed r m (v m t)) atTop (𝓝 y)) :
    evolution s C Z T r a x t = y := by
  have e := follows _ _ tr ha (fun m => project r m x)
  exact (sameLimit s C hb hc st dv (e.mono fun _ h => h.1) ha p
    (projected _ _ tr ha r x) ht l).limUnder_eq

theorem propagates (h : 6 ≤ 2*n) (nz : B ≠ 0) (sol : Evolution B D T X)
    (tr : FiniteFlow (2*n) (model B h) Z T)
    (rates : Spectral (2*n) (TorusDynamical.lift B h X) Z T)
    (path : ∀ᶠ m in atTop, Moves (2*n) (model B h) (Z m) T (v m))
    (ha : a ∈ T.closed) {p : ℕ} (hp : p ≤ n)
    (start : Tendsto (fun m => embed (2*p) m (v m a)) atTop (𝓝 x)) :
    TendstoUniformlyOn (fun m t => embed (2*p) m (v m t))
      (evolution (2*n) (model B h) Z T (2*p) a x) atTop T.closed := by
  obtain ⟨b,c,hb,hc,st⟩ := physicalOrders h nz sol tr rates p
  obtain ⟨W,u⟩ := strong h nz sol tr rates path ha hp start
  apply u.uniformCauchySeqOn.tendstoUniformlyOn_of_tendsto
  intro t ht
  rw [identifies _ _ tr hb hc st path ha start ht (u.tendsto_at ht)]
  exact u.tendsto_at ht
end Gravity.ClockTangent
