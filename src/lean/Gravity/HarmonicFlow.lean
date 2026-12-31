module
public import Gravity.HarmonicJets
public import Gravity.SpatialEnergy

/-! Propagation of the harmonic constraints. The unfiltered wave
equation has no differentiated cutoff or loss of a derivative. The
identification of the geometric jets and their first-order reduction
is an explicit hypothesis. -/
noncomputable section
@[expose] public section
namespace Gravity.HarmonicFlow
open SpatialEnergy HarmonicJets
open scoped RealInnerProductSpace
variable {E X : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The first-order system on C and its derivatives in three spatial
directions. The principal derivatives can be unbounded on E. -/
structure System (S R : Op E) (u v : E) (B : ℝ) where
  A : Fin 3 → Op E
  D : Fin 3 → E → E
  r : E
  sym : Sym S
  coercive : ‖u‖^2 ≤ energy S u
  bounded : ‖S‖ ≤ B
  time : ‖R‖ ≤ B
  principal : ∀ i, Sym (S * A i)
  ibp : ∀ i, ⟪D i u,(S * A i) u⟫ = -⟪u,D i ((S * A i) u)⟫
  space : ∀ i, ‖(S * A i) (D i u) - D i ((S * A i) u)‖ ≤ B * ‖u‖
  lower : ‖r‖ ≤ B*‖u‖
  evolution : v = (∑ i, A i (D i u)) + r

theorem bound {B : ℝ} {u v : E} {S R : Op E} (hb : 0 ≤ B) (s : System S R u v B) :
    |changeRate S R u v| ≤ (3*B^2+4*B) * energy S u := by
  have h (i : Fin 3) : |2 * ⟪s.A i (s.D i u), S u⟫| ≤ B * ‖u‖^2 := by
    have eq : ⟪s.A i (s.D i u), S u⟫ = ⟪s.D i u, (S*s.A i) u⟫ := by
      rw [← s.sym, ← s.principal i]
      rfl
    rw [eq, byParts _ _ (s.principal i) (s.ibp i)]
    refine (abs_real_inner_le_norm _ _).trans ?_
    exact (mul_le_mul_of_nonneg_left (s.space i) (norm_nonneg _)).trans_eq (by ring)
  have lead := (Finset.abs_sum_le_sum_abs _ Finset.univ).trans (Finset.sum_le_sum (fun i _ => h i))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at lead
  have low := remainder (δ := 0) u s.r s.bounded s.time (by simpa using s.lower)
  rw [changeRate, s.evolution, inner_add_left, sum_inner, mul_add, add_assoc, Finset.mul_sum]
  refine (abs_add_le _ _).trans ((add_le_add lead low).trans ?_)
  have he := mul_le_mul_of_nonneg_left s.coercive (show 0 ≤ 3*B^2+4*B by positivity)
  push_cast
  linarith

theorem uniqueness {B : ℝ} {T : Slab} {U W : ℝ → E} {S R : ℝ → Op E} (hb : 0 ≤ B)
    (init : U 0 = 0) (du : ∀ t, t ∈ T.closed → HasDerivAt U (W t) t)
    (ds : ∀ t, t ∈ T.closed → HasDerivAt S (R t) t)
    (sys : ∀ t, t ∈ T.closed → System (S t) (R t) (U t) (W t) B)
    (t : ℝ) (ht : t ∈ T.closed) : U t = 0 := by
  have est := SpinDynamics.both (F := fun s => energy (S s) (U s))
    (G := fun s => changeRate (S s) (R s) (U s) (W s)) (K := 3*B^2+4*B) (by positivity)
    (fun s hs => differentiate (du s hs) (ds s hs) (sys s hs).sym)
    (fun s hs => by
      have h := sys s hs
      rw [Real.norm_eq_abs, Real.norm_of_nonneg ((sq_nonneg _).trans h.coercive)]
      exact bound hb h) t ht
  have z : energy (S 0) (U 0) = 0 := by simp [energy, init]
  rw [z, norm_zero, zero_mul] at est
  have e := norm_eq_zero.mp (le_antisymm est (norm_nonneg _))
  have h := (sys t ht).coercive
  rw [e] at h
  exact norm_eq_zero.mp (by nlinarith)

structure Jet where
  metric₂ : Four
  metric₃ : Five
  p : Vec
  H : Two
  C : Vec
  D : Two
  A : Three
  curvature : Three
  lower : Three
  L : Three
  K : Four

def correction (z : Jet) (a b : Index) := gauge z.D a b + ∑ j, z.lower a b j * z.C j

def source (z : Jet) (b : Index) :=
  div z.A b + (∑ i, sign i * ∑ j, z.curvature i b j * z.C j) +
    2 * ∑ i, sign i * ∑ j, (z.L i b j * z.C j + ∑ k, z.K i b j k * z.D j k)

structure Reduced (z : Jet) (g : ℝ) : Prop where
  third : Third z.metric₃
  sym : ∀ a b, z.H a b = z.H b a
  scalar : tr z.H = 0
  commute : ∀ i b, z.A i b i - z.A b i i = ∑ j, z.curvature i b j * z.C j
  metric : ∀ a b, reverse (ricci z.metric₂) a b = g^2 * stress z.p a b + correction z a b
  differentiated : ∀ i b, reverse (ricci (z.metric₃ i)) i b =
    g^2 * reverse (productJet z.p z.H i) i b + gauge (z.A i) i b +
    ∑ j, (z.L i b j * z.C j + ∑ k, z.K i b j k * z.D j k)

theorem homogeneous {z : Jet} {g : ℝ} (r : Reduced z g) : source z = 0 := by
  funext b
  unfold source
  rw [wave r.third z.p z.C z.H z.D z.A z.curvature z.L z.K g r.sym r.scalar r.commute
    r.differentiated]
  change _ = (0:ℝ)
  ring

theorem initial {z : Jet} {g : ℝ} (r : Reduced z g)
    (gauge0 : z.C = 0) (tangent : ∀ i, i ≠ 0 → ∀ j, z.D i j = 0)
    (constraint : ∀ b, reverse (ricci z.metric₂) 0 b = g^2 * stress z.p 0 b) : z.D = 0 := by
  have normal (b : Index) : gauge z.D 0 b = 0 := by
    have h := (r.metric 0 b).symm.trans (constraint b)
    simpa [correction, gauge0] using h
  exact funext fun i => funext (normalZero z.D tangent normal i)

/-- The source is the full wave expression, prior to applying the
differentiated equations. This is the point at which the concrete wave
reduction and its norm estimates are needed. -/
theorem constrained {g B : ℝ} {T : Slab} (z : ℝ → X → Jet) (U W : ℝ → E) (S R : ℝ → Op E)
    (hb : 0 ≤ B)
    (reduced : ∀ t, t ∈ T.closed → ∀ x, Reduced (z t x) g)
    (gauge0 : ∀ x, (z 0 x).C = 0)
    (tangent : ∀ x i, i ≠ 0 → ∀ j, (z 0 x).D i j = 0)
    (constraint : ∀ x b, reverse (ricci (z 0 x).metric₂) 0 b = g^2 * stress (z 0 x).p 0 b)
    (faithful : ∀ t, t ∈ T.closed → (U t = 0 ↔ ∀ x, (z t x).C = 0 ∧ (z t x).D = 0))
    (du : ∀ t, t ∈ T.closed → HasDerivAt U (W t) t)
    (ds : ∀ t, t ∈ T.closed → HasDerivAt S (R t) t)
    (inject : ℝ → (X → Vec) → E) (zero : ∀ t, inject t 0 = 0)
    (system : ∀ t, t ∈ T.closed → System (S t) (R t) (U t)
      (W t - inject t (fun x => source (z t x))) B)
    (t : ℝ) (ht : t ∈ T.closed) (x : X) :
    (z t x).C = 0 ∧ (z t x).D = 0 ∧
    ∀ a b, reverse (ricci (z t x).metric₂) a b = g^2 * stress (z t x).p a b := by
  have h0 : 0 ∈ T.closed := T.zero
  have init : U 0 = 0 := (faithful 0 h0).mpr fun y =>
    ⟨gauge0 y, initial (reduced 0 h0 y) (gauge0 y) (tangent y) (constraint y)⟩
  have sys (s : ℝ) (hs : s ∈ T.closed) : System (S s) (R s) (U s) (W s) B := by
    have h := system s hs
    rw [show (fun y => source (z s y)) = 0 from funext fun y => homogeneous (reduced s hs y),
      zero, sub_zero] at h
    exact h
  obtain ⟨hc,hd⟩ := (faithful t ht).mp (uniqueness hb init du ds sys t ht) x
  refine ⟨hc, hd, fun a b => ?_⟩
  rw [(reduced t ht x).metric]
  simp [correction, HarmonicJets.gauge, HarmonicJets.reverse, HarmonicJets.tr, hc, hd]

end Gravity.HarmonicFlow
