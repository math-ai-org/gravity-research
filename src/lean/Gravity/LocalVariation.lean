module
public import Gravity.GaugeVariation
public import Gravity.BoundaryFlux
public import Gravity.ClockVariation

/-! Split the off-shell first variation into the inverse-metric volume
and curvature variations, the scalar kinetic term and the gauge term.
In particular the matter input contains no stress tensor. -/
noncomputable section
@[expose] public section
namespace Gravity.LocalVariation
open HarmonicFlow HarmonicJets LegendreFlow GaugeVariation MeasureTheory
open scoped ContDiff

def volumeFactor (d : ℝ) := (Real.sqrt d)⁻¹
def kinetic (z : Jet) := tr (fun i j => z.p i * z.p j)
def scalarDensity (z : Jet) (d : ℝ) (q : Vec) (r : ℝ) :=
  -volumeFactor d / 2 * ∑ i, sign i * (z.p i + r * q i)^2

def scalarTerm (z : Jet) (d : ℝ) (q : Vec) := deriv (scalarDensity z d q) 0

theorem scalarDerivative (z : Jet) (d : ℝ) (q : Vec) :
    scalarTerm z d q = -volumeFactor d * ∑ i, sign i * (z.p i * q i) := by
  have h (i : Index) : HasDerivAt (fun r => sign i * (z.p i + r * q i)^2)
      (2 * (sign i * (z.p i * q i))) 0 := by
    convert (((((hasDerivAt_id' (0 : ℝ)).mul_const (q i)).const_add (z.p i)).pow 2).const_mul
      (sign i)) using 1
    simp; ring
  have step : HasDerivAt (scalarDensity z d q)
      (-volumeFactor d / 2 * ∑ i, 2 * (sign i * (z.p i * q i))) 0 :=
    (HasDerivAt.fun_sum fun i _ => h i).const_mul _
  rw [scalarTerm,step.deriv,← Finset.mul_sum]
  ring

def scalarFlux (z : Jet) (d φ : ℝ) (q : Vec) :=
  -volumeFactor d * ∑ i, sign i * (z.p i * q i + φ * z.H i i)

theorem scalarParts (z : Jet) (d φ : ℝ) (q : Vec) (B : ℝ) :
    scalarTerm z d q = φ * (volumeFactor d * GaugeVariation.residual B z none) + scalarFlux z d φ q := by
  simp only [scalarDerivative, scalarFlux, GaugeVariation.residual, tr, mul_add, Finset.sum_add_distrib]
  simp only [mul_left_comm (sign _) φ, ← Finset.mul_sum]
  ring

def metricTerm (B : ℝ) (z : Jet) (d φ : ℝ) (i j : Index) (D R : ℝ → ℝ)
    (G : ClockVariation.Background z) (A : Three) :=
  deriv (ScalarVariation.density B (kinetic z) (φ * (z.p i*z.p j)) D R) 0 +
    ClockVariation.term G B d A i j φ

theorem metricParts (B : ℝ) (z : Jet) (d φ l : ℝ) (i j : Index) (D R : ℝ → ℝ)
    (G : ClockVariation.Background z) (A : Three)
    (pos : 0 < d) (d0 : D 0 = d) (r0 : R 0 = tr (ricci z.metric₂))
    (jacobi : HasDerivAt D (d * (φ * η i j)) 0)
    (palatini : HasDerivAt R (φ * ricci z.metric₂ i j + l) 0) :
    metricTerm B z d φ i j D R G A =
      φ * (volumeFactor d * GaugeVariation.residual B z (some (i,j))) +
        volumeFactor d * (B * (l + ClockVariation.flux z A i j φ)) := by
  have h := ScalarVariation.first D R B (kinetic z) (φ * (z.p i*z.p j)) (φ * η i j)
    (φ * ricci z.metric₂ i j) l (by rw [d0]; exact pos) (by rw [d0]; exact jacobi) palatini
  rw [metricTerm, h.deriv, d0, r0, ClockVariation.parts _ _ _ _ _ _ _ pos]
  simp only [GaugeVariation.residual, stress, HarmonicJets.reverse, kinetic, volumeFactor]
  ring

open TimeTest Realization Set

structure Coefficients (z : ℝ → Patch → Jet) (d : ℝ → Patch → ℝ) (T : Slab) : Prop where
  positive : ∀ t ∈ interiorTime T, ∀ x, 0 < d t x
  smooth : ContinuousOn d.uncurry (interiorTime T ×ˢ univ)
  h : ∀ i j, ContinuousOn (fun y : ℝ × Patch => (z y.1 y.2).H i j) (interiorTime T ×ˢ univ)
  p : ∀ i, ContinuousOn (fun y : ℝ × Patch => (z y.1 y.2).p i) (interiorTime T ×ˢ univ)
  ric : ∀ i j, ContinuousOn (fun y : ℝ × Patch => ricci (z y.1 y.2).metric₂ i j)
    (interiorTime T ×ˢ univ)
  clock : ∀ i j, ContinuousOn (fun y : ℝ × Patch => correction (z y.1 y.2) i j)
    (interiorTime T ×ˢ univ)

def coeff (B : ℝ) (z : ℝ → Patch → Jet) (d : ℝ → Patch → ℝ)
    (a : Component) (t : ℝ) (x : Patch) := volumeFactor (d t x) * GaugeVariation.residual B (z t x) a

variable {z : ℝ → Patch → Jet} {d : ℝ → Patch → ℝ} {T : Slab}

theorem continuous (reg : Coefficients z d T) (B : ℝ) (a : Component) :
    ContinuousOn (coeff B z d a).uncurry (interiorTime T ×ˢ univ) := by
  have c : ContinuousOn (fun y : ℝ × Patch => volumeFactor (d y.1 y.2)) (interiorTime T ×ˢ univ) :=
    reg.smooth.sqrt.inv₀ fun y hy => (Real.sqrt_pos.mpr (reg.positive y.1 hy.1 y.2)).ne'
  change ContinuousOn (fun y : ℝ × Patch => volumeFactor (d y.1 y.2) *
    GaugeVariation.residual B (z y.1 y.2) a) _
  apply c.mul
  have hh := reg.h
  have hp := reg.p
  have hr := reg.ric
  have hg := reg.clock
  rcases a with _ | ⟨i,j⟩
  · simp only [GaugeVariation.residual, tr]
    fun_prop
  · simp only [GaugeVariation.residual, stress, HarmonicJets.reverse, tr]
    fun_prop

theorem slice (reg : Coefficients z d T) (B : ℝ) (a : Component) {t : ℝ}
    (ht : t ∈ T.core) : Continuous (coeff B z d a t) :=
  (continuous reg B a).comp_continuous (continuous_const.prodMk continuous_id)
    (fun _ => ⟨ht,mem_univ _⟩)

theorem pairing (reg : Coefficients z d T) (B : ℝ) (a : Component)
    {φ : Patch → ℝ} (h : Continuous φ) (hc : HasCompactSupport φ) :
    ContinuousOn (fun t => ∫ x, φ x * coeff B z d a t x) (interiorTime T) := by
  refine continuousOn_integral_of_compact_support
    (f := fun t x => φ x * coeff B z d a t x) hc.isCompact
      ((h.comp continuous_snd).continuousOn.mul (continuous reg B a)) ?_
  intro t x _ hx
  have zero : φ x = 0 := by
    by_contra ne
    exact hx (subset_tsupport φ ne)
  rw [zero,zero_mul]

theorem splitIntegral (w : ℝ) {r j f φ : Patch → ℝ} (c : Continuous f)
    (h : Continuous φ) (hc : HasCompactSupport φ) (hf : Integrable j)
    (e : ∀ x, r x = w * φ x * f x + j x) :
    (∫ x, r x) = w * (∫ x, φ x * f x) + ∫ x, j x := by
  have int : Integrable (fun x => w * (φ x * f x)) :=
    ((h.mul c).integrable_of_hasCompactSupport hc.mul_right).const_mul w
  simp_rw [e, mul_assoc w]
  rw [integral_add int hf, integral_const_mul]

variable {E Q P W : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Kinematics and regularity of the paths used to test a density. No
momentum evolution equation is part of this condition. -/
def Admissible (L : Model E Q P W) (region : Set E) (U V : ℝ → E) (T : Slab) :=
  ContinuousOn V (interiorTime T) ∧ ∀ t, t ∈ T.core → U t ∈ region ∧
    HasDerivAt U (V t) t ∧ L.incl (L.position (V t)) = L.velocity (U t)

/-- The same lifts and fields are used on every compatible path.
The boundary identities concern full spacetime divergences. In
particular, a time derivative need not integrate to zero in space. -/
structure Input (L : Model E Q P W) (B : ℝ) where
  region : Set E
  jet : E → E → Patch → Jet
  background : ∀ u v x, ClockVariation.Background (jet u v x)
  det : E → Patch → ℝ
  test : E → Component → (Patch → ℝ) → Q
  grad : E → ℝ → ℝ → ℝ → (Patch → ℝ) → Patch → Vec
  regular : ∀ U V T, Admissible L region U V T →
    Coefficients (fun s => jet (U s) (V s)) (fun s => det (U s)) T
  scalar : ∀ U V T, Admissible L region U V T →
    ∀ a b, uIcc a b ⊆ interiorTime T → ∀ φ : Patch → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      let z := fun s => jet (U s) (V s)
      let d := fun s => det (U s)
      let q := fun s => grad (U s) a b s φ
      let j := fun s x => scalarFlux (z s x) (d s x) (window a b s * φ x) (q s x)
      BoundaryFlux.Variation L U a b (fun s => test (U s) none φ)
        (fun s x => scalarTerm (z s x) (d s x) (q s x)) j
  metric : ∀ U V T, Admissible L region U V T →
    ∀ a b, uIcc a b ⊆ interiorTime T → ∀ i j, ∀ φ : Patch → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      let z := fun s => jet (U s) (V s)
      let d := fun s => det (U s)
      let ψ := fun s x => window a b s * φ x
      ∃ C : ∀ s x, NormalVariation.Curve (z s x).metric₂,
      let flux := fun s x => volumeFactor (d s x) * (B *
        (tr (NormalVariation.linearRic (C s x).dD) +
          ClockVariation.flux (z s x) (C s x).dΓ i j (ψ s x)))
      BoundaryFlux.Variation L U a b (fun s => test (U s) (some (i,j)) φ)
        (fun s x => metricTerm B (z s x) (d s x) (ψ s x) i j
          (NormalVariation.determinant (d s x) i j (ψ s x))
          (NormalVariation.scalar (C s x) i j (ψ s x)) (background (U s) (V s) x)
          (C s x).dΓ) flux

variable {L : Model E Q P W} {B g : ℝ} (F : Input L B) {U V : ℝ → E}

def path (U V : ℝ → E) (t : ℝ) := F.jet (U t) (V t)

theorem first (stat : Stationary L U V T) (ad : Admissible L F.region U V T)
    {t : ℝ} (ht : t ∈ T.core) (k : Component)
    (φ : Patch → ℝ) (h : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫ x, φ x * coeff B (path F U V) (fun s => F.det (U s)) k t x) = 0 := by
  have reg := F.regular U V T ad
  refine TimeTest.localize (pairing reg B k h.continuous hc) (fun a b sub => ?_) ht
  rcases k with _ | ⟨i,j⟩
  · obtain ⟨int, data⟩ := BoundaryFlux.integrate (F.scalar U V T ad a b sub φ h hc)
    refine balance stat sub data (fun s hs => ?_)
    refine splitIntegral _ (slice reg B none (sub hs)) h.continuous hc (int s hs) ?_
    intro x
    exact scalarParts _ _ _ _ B
  · obtain ⟨C, variation⟩ := F.metric U V T ad a b sub i j φ h hc
    obtain ⟨int, data⟩ := BoundaryFlux.integrate variation
    refine balance stat sub data (fun s hs => ?_)
    refine splitIntegral _ (slice reg B (some (i,j)) (sub hs)) h.continuous hc (int s hs) ?_
    intro x
    exact metricParts B _ _ _ _ _ _ _ _ (F.background (U s) (V s) x) (C s x).dΓ
      (reg.positive s (sub hs) x)
      (NormalVariation.detBase _ _ _ _) (NormalVariation.scalarBase (C s x) _ _ _)
      (NormalVariation.detDerivative _ _ _ _) (NormalVariation.derivative (C s x) _ _ _)

theorem equations (unit : 2*B*g^2 = 1) (stat : Stationary L U V T)
    (ad : Admissible L F.region U V T) (t : ℝ) (ht : t ∈ T.core) (x : Patch) :
    metric g (path F U V t x) ∧ tr (path F U V t x).H = 0 := by
  have reg := F.regular U V T ad
  exact localized (path F U V t) (fun x => volumeFactor (F.det (U t) x)) unit
    (fun x => inv_pos.mpr (Real.sqrt_pos.mpr (reg.positive t ht x)))
    (fun a => slice reg B a ht) (first F stat ad ht) x

end Gravity.LocalVariation
