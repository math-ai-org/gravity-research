module
public import Gravity.HarmonicFlow
public import Gravity.ScalarLocalization

/-! From the first variation to harmonic constraint propagation.
Differentiation of the reduced equations is carried out along
frame curves, separately from the geometric identities on their jets. -/
noncomputable section
@[expose] public section
namespace Gravity.GaugeVariation
open HarmonicFlow HarmonicJets MeasureTheory Set Filter
open scoped Topology ContDiff

abbrev Patch := ScalarLocalization.Patch
abbrev Component := Option (Index × Index)

def residual (B : ℝ) (z : Jet) : Component → ℝ
  | none => tr z.H
  | some (i,j) => B * (reverse (ricci z.metric₂) i j - correction z i j) - stress z.p i j / 2

def metric (g : ℝ) (z : Jet) :=
  ∀ i j, reverse (ricci z.metric₂) i j = g^2 * stress z.p i j + correction z i j

variable {B g : ℝ} {T : Slab} {α : Type}

/-- Spatial localization after temporal testing. -/
theorem localized (z : Patch → Jet) (d : Patch → ℝ) (unit : 2*B*g^2 = 1)
    (positive : ∀ x, 0 < d x)
    (cont : ∀ a, Continuous (fun x => d x * residual B (z x) a))
    (weak : ∀ a, ∀ φ : Patch → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, φ x * (d x * residual B (z x) a)) = 0) (x : Patch) :
    metric g (z x) ∧ tr (z x).H = 0 := by
  have zero (a : Component) : residual B (z x) a = 0 := by
    have h := ScalarLocalization.localize (μ := volume) (cont a) (fun ζ hz hc => by
      simpa only [sq, Pi.mul_apply] using weak a (ζ*ζ) (hz.mul hz) hc.mul_right) x
    exact (mul_eq_zero.mp h).resolve_left (positive x).ne'
  refine ⟨fun i j => ?_, zero none⟩
  have h := zero (some (i,j))
  rw [residual] at h
  linear_combination 2*g^2*h - (reverse (ricci (z x).metric₂) i j - correction (z x) i j)*unit

theorem dReverse {A : ℝ → Two} {D : Two}
    (h : ∀ a b, HasDerivAt (fun t => A t a b) (D a b) 0) (a b : Index) :
    HasDerivAt (fun t => reverse (A t) a b) (reverse D a b) 0 := by
  have dt : HasDerivAt (fun t => tr (A t)) (tr D) 0 :=
    HasDerivAt.fun_sum fun i _ => (h i i).const_mul (sign i)
  exact (h a b).fun_sub ((dt.const_mul (η a b)).div_const 2)

/-- Independent geometric data along one normal frame direction.
The derivative of the lower-order term is split into C and ∇C parts. -/
structure Direction (z : Jet) (q : ℝ → Jet) (i : Index) : Prop where
  base : q 0 = z
  grav : ∀ a b, HasDerivAt (fun t => ricci (q t).metric₂ a b)
    (ricci (z.metric₃ i) a b) 0
  matter : ∀ a, HasDerivAt (fun t => (q t).p a) (z.H i a) 0
  gaugeJet : ∀ a b, HasDerivAt (fun t => (q t).D a b) (z.A i a b) 0
  lower : ∀ b, HasDerivAt (fun t => ∑ j, (q t).lower i b j * (q t).C j)
    (∑ j, (z.L i b j * z.C j + ∑ k, z.K i b j k * z.D j k)) 0

theorem differentiated {z : Jet} {q : ℝ → Jet} {i : Index} (d : Direction z q i)
    (eq : ∀ᶠ t in 𝓝 0, metric g (q t)) (b : Index) :
    reverse (ricci (z.metric₃ i)) i b =
    g^2 * reverse (productJet z.p z.H i) i b + HarmonicJets.gauge (z.A i) i b +
    ∑ j, (z.L i b j * z.C j + ∑ k, z.K i b j k * z.D j k) := by
  have p (a b : Index) : HasDerivAt (fun t => (q t).p a * (q t).p b)
      (productJet z.p z.H i a b) 0 := by
    have h := (d.matter a).fun_mul (d.matter b)
    rw [d.base] at h
    exact h
  have matter := dReverse (A := fun t a b => (q t).p a * (q t).p b) p i b
  have gauge := dReverse (A := fun t a b => ((q t).D a b + (q t).D b a)/2)
    (D := fun a b => (z.A i a b + z.A i b a)/2)
    (fun a b => ((d.gaugeJet a b).fun_add (d.gaugeJet b a)).div_const 2) i b
  have grav := dReverse (A := fun t => ricci (q t).metric₂) d.grav i b
  rw [add_assoc]
  refine grav.unique (((matter.const_mul (g^2)).fun_add
    (gauge.fun_add (d.lower b))).congr_of_eventuallyEq ?_)
  filter_upwards [eq] with t ht
  exact ht i b


/-- Directions may use a different frame for each base point. No single
frame is required to have vanishing connection on an open set. -/
structure Geometry (z : ℝ → Patch → Jet) (other : α → ℝ → Patch → Jet) (T : Slab) : Prop where
  centre : 0 ∈ T.core
  gaugeCont : ∀ x i, ContinuousOn (fun t => (z t x).C i) T.closed
  hessCont : ∀ x i j, ContinuousOn (fun t => (z t x).H i j) T.closed
  gradCont : ∀ x i, ContinuousOn (fun t => (z t x).p i) T.closed
  ricCont : ∀ x i j, ContinuousOn (fun t => ricci (z t x).metric₂ i j) T.closed
  metricSym : ∀ t, t ∈ T.core → ∀ x, Third (z t x).metric₃
  scalarSym : ∀ t, t ∈ T.core → ∀ x a b, (z t x).H a b = (z t x).H b a
  comm : ∀ t, t ∈ T.core → ∀ x i b, (z t x).A i b i - (z t x).A b i i =
    ∑ j, (z t x).curvature i b j * (z t x).C j
  curves : ∀ t, t ∈ T.core → ∀ x i, ∃ r : α, ∃ τ : ℝ → ℝ, ∃ y : ℝ → Patch,
    (∀ᶠ s in 𝓝 0, τ s ∈ T.core) ∧ Direction (z t x) (fun s => other r (τ s) (y s)) i

theorem reduced {z : ℝ → Patch → Jet}
    (eq : ∀ t, t ∈ T.core → ∀ x, metric g (z t x) ∧ tr (z t x).H = 0)
    {other : α → ℝ → Patch → Jet}
    (alt : ∀ r t, t ∈ T.core → ∀ x, metric g (other r t x))
    (geom : Geometry z other T) (t : ℝ) (ht : t ∈ T.core) (x : Patch) :
    Reduced (z t x) g := by
  have e := eq t ht x
  refine ⟨geom.metricSym t ht x, geom.scalarSym t ht x, e.2,
    geom.comm t ht x, e.1, fun i b => ?_⟩
  obtain ⟨r, τ, y, stay, d⟩ := geom.curves t ht x i
  refine differentiated d ?_ b
  filter_upwards [stay] with s hs
  exact alt r _ hs (y s)

/-- The first-order representation of the constraint wave and the
identification of its energy variables with the geometric jets. -/
structure Reduction (Y : Type) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (z : ℝ → Patch → Jet) (T : Slab) where
  u : ℝ → Y
  v : ℝ → Y
  S : ℝ → SpatialEnergy.Op Y
  R : ℝ → SpatialEnergy.Op Y
  bound : ℝ
  nonneg : 0 ≤ bound
  faithful : ∀ t, t ∈ T.core → (u t = 0 ↔ ∀ x, (z t x).C = 0 ∧ (z t x).D = 0)
  du : ∀ t, t ∈ T.core → HasDerivAt u (v t) t
  ds : ∀ t, t ∈ T.core → HasDerivAt S (R t) t
  inject : ℝ → (Patch → Vec) → Y
  zero : ∀ t, inject t 0 = 0
  system : ∀ t, t ∈ T.core → System (S t) (R t) (u t)
    (v t - inject t (fun x => source (z t x))) bound

def Initial (z : ℝ → Patch → Jet) (g : ℝ) :=
  (∀ x, (z 0 x).C = 0) ∧
  (∀ x i, i ≠ 0 → ∀ j, (z 0 x).D i j = 0) ∧
  ∀ x b, reverse (ricci (z 0 x).metric₂) 0 b = g^2 * stress (z 0 x).p 0 b

def EinsteinScalar (z : ℝ → Patch → Jet) (g : ℝ) (T : Slab) :=
  ∀ t, t ∈ T.closed → ∀ x, (z t x).C = 0 ∧ tr (z t x).H = 0 ∧
    ∀ a b, reverse (ricci (z t x).metric₂) a b = g^2 * stress (z t x).p a b

theorem endpoints {f h : ℝ → ℝ} (pos : T.lo < T.hi)
    (cf : ContinuousOn f T.closed) (ch : ContinuousOn h T.closed)
    (inside : ∀ t, t ∈ T.core → f t = h t) (t : ℝ) (ht : t ∈ T.closed) : f t = h t := by
  exact Slab.extend pos cf ch inside t ht

theorem einstein {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {z : ℝ → Patch → Jet}
    (eq : ∀ t, t ∈ T.core → ∀ x, metric g (z t x) ∧ tr (z t x).H = 0)
    {other : α → ℝ → Patch → Jet}
    (alt : ∀ r t, t ∈ T.core → ∀ x, metric g (other r t x))
    (geom : Geometry z other T) (wave : Reduction Y z T)
    (init : Initial z g) (pos : T.lo < T.hi) : EinsteinScalar z g T := by
  have inside (t : ℝ) (ht : t ∈ T.core) (x : Patch) :
      (z t x).C = 0 ∧ tr (z t x).H = 0 ∧
      ∀ a b, reverse (ricci (z t x).metric₂) a b = g^2 * stress (z t x).p a b := by
    have r := reduced eq alt geom
    have h := constrained (T := Slab.segment t) z wave.u wave.v wave.S wave.R wave.nonneg
      (fun s hs => r s (Slab.between geom.centre ht hs)) init.1 init.2.1 init.2.2
      (fun s hs => wave.faithful s (Slab.between geom.centre ht hs)) (fun s hs => wave.du s (Slab.between geom.centre ht hs))
      (fun s hs => wave.ds s (Slab.between geom.centre ht hs)) wave.inject wave.zero
      (fun s hs => wave.system s (Slab.between geom.centre ht hs)) t (Slab.finish t) x
    exact ⟨h.1, (r t ht x).scalar, h.2.2⟩
  intro t ht x
  have hc := geom.hessCont x
  have hp := geom.gradCont x
  have hr := geom.ricCont x
  refine ⟨funext (fun i => endpoints (h := fun _ => 0) pos (geom.gaugeCont x i)
    continuousOn_const (fun s hs => congrFun (inside s hs x).1 i) t ht), ?_, ?_⟩
  · refine endpoints (f := fun s => tr (z s x).H) (h := fun _ => 0)
      pos ?_ continuousOn_const (fun s hs => (inside s hs x).2.1) t ht
    unfold tr
    fun_prop
  · intro a b
    refine endpoints (f := fun s => reverse (ricci (z s x).metric₂) a b)
      (h := fun s => g^2 * stress (z s x).p a b) pos ?_ ?_
      (fun s hs => (inside s hs x).2.2 a b) t ht
    · unfold reverse tr
      fun_prop
    · unfold stress reverse tr
      fun_prop

end Gravity.GaugeVariation
