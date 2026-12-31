module
public import Gravity.HarmonicDensity
public import Gravity.TorusLegendre
public import Gravity.TorusCoordinates
public import Gravity.TorusGradient
public import Mathlib.Analysis.Normed.Operator.Banach

/-! Passage from the local velocity polynomial to the spatial integral.
The two Fourier syntheses are dual with respect to the normalized
volume. Closure under the pointwise inverse is a regularity hypothesis. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusDensity
open MeasureTheory TorusModes TorusLegendre
open TorusParseval (Torus volume48)
open TorusFrame (tangent cotangent)
open HarmonicDensity HarmonicSymbol
open scoped ContDiff

structure Background where
  volume : Torus → ℝ
  time : Torus → HarmonicJets.Vec
  spatial : Torus → Data
  basis : Torus → TorusFrame.Frame

def kinetic (s : ℕ) (F : Background) (B : ℝ) (u : H) (x : Torus) :=
  momentum B (F.volume x) (F.time x) (tangent F.basis s u x).1 (tangent F.basis s u x).2

def mixed (F : Background) (B : ℝ) (x : Torus) :=
  offset B (F.volume x) (F.time x) (F.spatial x)

def static (F : Background) (B : ℝ) (x : Torus) :=
  HarmonicDensity.density B (F.volume x) (F.spatial x)

def localAction (s : ℕ) (F : Background) (B : ℝ) (u : H) (x : Torus) :=
  HarmonicDensity.density B (F.volume x)
    (F.spatial x + direction (F.time x) (tangent F.basis s u x))

def work (s : ℕ) (F : Background) (p u : H) (x : Torus) :=
  dual (cotangent F.basis s p x) (tangent F.basis s u x).1 (tangent F.basis s u x).2

variable {s : ℕ} {C : Coefficients} {B : ℝ} {q : H} {F : Background}

/-- The offset, kinetic coefficient and static term are tested separately.
No Legendre identity or field equation is an input. -/
structure Representation (s : ℕ) (C : Coefficients) (B : ℝ) (q : H) (F : Background) : Prop where
  volume : ∀ x, 0 < F.volume x
  time : ∀ x, squared (F.time x) < 0
  kineticRead : ∀ u, cotangent F.basis s (C.kinetic q u) =ᵐ[volume48] kinetic s F B u
  mixedRead : cotangent F.basis s (C.mixed q) =ᵐ[volume48] mixed F B
  staticRead : Integrable (static F B) volume48 ∧ C.static q = ∫ x, static F B x ∂volume48
  closed : ∀ p, ∃ u, ∀ᵐ x ∂volume48, tangent F.basis s u x =
    HarmonicSymbol.velocity B (F.volume x) (F.time x) (mixed F B x) (cotangent F.basis s p x)

theorem parseval (s : ℕ) (F : Background) (p u : H) :
    Integrable (work s F p u) volume48 ∧ pair s p u = ∫ x, work s F p u x ∂volume48 :=
  TorusFrame.pair F.basis s p u

theorem pairSym (s : ℕ) (p u : H) : pair s p u = pair s u p := by
  change inner ℝ (lower (2*s) p) u = inner ℝ (lower (2*s) u) p
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  refine tsum_congr fun j => ?_
  simp only [lower,applyMul,Real.inner_apply]
  ring

theorem injective (s : ℕ) (F : Background) (u w : H) :
    (tangent F.basis s u =ᵐ[volume48] tangent F.basis s w → u = w) ∧
    (cotangent F.basis s u =ᵐ[volume48] cotangent F.basis s w → u = w) := by
  constructor
  · intro eq
    apply separates s
    intro p
    rw [(parseval s F _ _).2,(parseval s F p w).2]
    apply integral_congr_ae
    filter_upwards [eq] with x h
    rw [work,work,h]
  · intro eq
    apply separates s
    intro p
    rw [pairSym s p u,pairSym s p w,(parseval s F _ _).2,(parseval s F w p).2]
    apply integral_congr_ae
    filter_upwards [eq] with x h
    rw [work,work,h]

theorem solve (R : Representation s C B q F) (coupling : B ≠ 0) (p u : H) :
    C.kinetic q u + C.mixed q = p ↔ ∀ᵐ x ∂volume48, tangent F.basis s u x =
      HarmonicSymbol.velocity B (F.volume x) (F.time x) (mixed F B x) (cotangent F.basis s p x) := by
  have e : C.kinetic q u + C.mixed q = p ↔ cotangent F.basis s (C.kinetic q u + C.mixed q)
      =ᵐ[volume48] cotangent F.basis s p :=
    ⟨fun h => by rw [h],(injective s F _ _).2⟩
  rw [e]
  have both := TorusFrame.cotangentAdd F.basis s (C.kinetic q u) (C.mixed q)
  apply Filter.eventually_congr
  filter_upwards [both,R.kineticRead u,R.mixedRead] with x h a b
  rw [h,Pi.add_apply,a,b,add_comm]
  exact HarmonicDensity.solve _ coupling (R.volume x) (R.time x)
    (representSym _) ((F.basis x).symmetric _)

theorem inverse (R : Representation s C B q F) (coupling : B ≠ 0) :
    (C.kinetic q).IsInvertible := by
  have inj : Function.Injective (C.kinetic q) := by
    intro u w eq
    apply (injective s F _ _).1
    let p := C.kinetic q u + C.mixed q
    filter_upwards [(solve R coupling p u).mp rfl,
      (solve R coupling p w).mp (by rw [← eq])] with x a b
    exact a.trans b.symm
  have surj : Function.Surjective (C.kinetic q) := by
    intro p
    obtain ⟨u,hu⟩ := R.closed (p + C.mixed q)
    exact ⟨u,add_right_cancel ((solve R coupling _ _).mpr hu)⟩
  exact ⟨ContinuousLinearEquiv.ofBijective (C.kinetic q)
    (LinearMap.ker_eq_bot.mpr inj) (LinearMap.range_eq_top.mpr surj),rfl⟩

theorem symmetric (R : Representation s C B q F) (u w : H) :
    pair s (C.kinetic q u) w = pair s (C.kinetic q w) u := by
  rw [(parseval s F _ _).2,(parseval s F _ u).2]
  apply integral_congr_ae
  filter_upwards [R.kineticRead u,R.kineticRead w] with x a b
  simp only [work,a,b,kinetic]
  exact HarmonicDensity.symmetric _ _ _ (tangent F.basis s u x) (tangent F.basis s w x)

theorem polynomial (R : Representation s C B q F) (u : H) :
    ∀ᵐ x ∂volume48, localAction s F B u x =
      work s F (C.kinetic q u) u x / 2 + work s F (C.mixed q) u x + static F B x := by
  filter_upwards [R.kineticRead u,R.mixedRead] with x a b
  simp only [work,a,b]
  exact offShell _ _ _ _ ((F.basis x).symmetric _)

theorem integral (R : Representation s C B q F) (u : H) :
    Integrable (localAction s F B u) volume48 ∧
    action s C (q,u) = ∫ x, localAction s F B u x ∂volume48 := by
  obtain ⟨a,ea⟩ := parseval s F (C.kinetic q u) u
  obtain ⟨b,eb⟩ := parseval s F (C.mixed q) u
  obtain ⟨c,ec⟩ := R.staticRead
  have e : localAction s F B u =ᵐ[volume48] fun x =>
      work s F (C.kinetic q u) u x / 2 + work s F (C.mixed q) u x + static F B x := polynomial R u
  refine ⟨(((a.div_const 2).fun_add b).fun_add c).congr e.symm,?_⟩
  rw [integral_congr_ae e]
  rw [integral_add ((a.div_const 2).fun_add b) c,integral_add (a.div_const 2) b,integral_div,
    ← ea,← eb,← ec]
  rfl

theorem hamiltonian {x : Phase} (R : Representation s C B x.fst F) :
    LegendreFlow.energy (system s C) x =
      ∫ y, work s F x.snd (TorusLegendre.velocity C x) y -
        localAction s F B (TorusLegendre.velocity C x) y ∂volume48 := by
  let u := TorusLegendre.velocity C x
  change pair s x.snd u - action s C (x.fst,u) = _
  rw [(parseval s F x.snd u).2,(integral R u).2,
    integral_sub (parseval s F _ _).1 (integral R _).1]


def background (s : ℕ) (q : H) (E : Torus → TorusCoordinates.Tetrad) : Background where
  basis x := TorusCoordinates.frame (E x)
  volume x := |(E x).R.det|
  time x := TorusCoordinates.time (E x)
  spatial x := ∑ i : Fin 3, direction (fun a => (E x).E a i.succ)
    ((TorusCoordinates.frame (E x)).forward (TorusFrame.read s (TorusGradient.gradient i q) x))

structure Atlas (s : ℕ) (C : Coefficients) (B : ℝ) where
  region : Set H
  openRegion : IsOpen region
  tetrad : H → Torus → TorusCoordinates.Tetrad
  orthonormal : ∀ q ∈ region, ∀ᵐ x ∂volume48,
    TorusCoordinates.Orthonormal (tetrad q x) (TorusCoordinates.metric s q x)
  read : ∀ q ∈ region, Representation s C B q (background s q (tetrad q))
  smooth : ∀ q ∈ region, ContDiffAt ℝ ∞ C.kinetic q ∧ ContDiffAt ℝ ∞ C.mixed q ∧
    ContDiffAt ℝ ∞ C.static q

variable (A : Atlas s C B)

def Atlas.frame (q : H) := background s q (A.tetrad q)

theorem detVolume (hq : q ∈ A.region) :
    ∀ᵐ x ∂volume48, (A.frame q).volume x =
      Real.sqrt (-(TorusCoordinates.metric s q x).det) := by
  filter_upwards [A.orthonormal q hq] with x ortho
  exact (TorusCoordinates.volumeLaw _ ortho).symm

theorem regular (coupling : B ≠ 0) (hq : q ∈ A.region) : q ∈ chartRegion s C := by
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [A.openRegion.mem_nhds hq] with y hy
  obtain ⟨a,b,c⟩ := A.smooth y hy
  exact ⟨a,b,c,inverse (A.read y hy) coupling,symmetric (A.read y hy)⟩

theorem momentumRead {x : Phase} (coupling : B ≠ 0) (hx : x.fst ∈ A.region) :
    let F := A.frame x.fst
    ∀ᵐ y ∂volume48, tangent F.basis s (TorusLegendre.velocity C x) y =
      HarmonicSymbol.velocity B (F.volume y) (F.time y) (mixed F B y) (cotangent F.basis s x.snd y) := by
  have r := A.read _ hx
  exact (solve r coupling _ _).mp
    ((TorusLegendre.solve C (inverse r coupling) _).mp rfl).symm

/-- The local Hamiltonian is computed from the metric, its spatial first
derivatives, the scalar and the momenta. No operator on sequence space
enters the integrand. -/
def density (s : ℕ) (B : ℝ) (E : H → Torus → TorusCoordinates.Tetrad)
    (x : Phase) (y : Torus) :=
  let F := background s x.fst (E x.fst)
  let p := cotangent F.basis s x.snd y
  let v := Real.sqrt (-(TorusCoordinates.metric s x.fst y).det)
  let o := offset B v (F.time y) (F.spatial y)
  let u := HarmonicSymbol.velocity B v (F.time y) o p
  dual p u.1 u.2 - HarmonicDensity.density B v
    (F.spatial y + direction (F.time y) u)

def hamiltonianAt (s : ℕ) (B : ℝ) (E : H → Torus → TorusCoordinates.Tetrad)
    (m : ℕ) (z : Modes m) :=
  ∫ y, density s B E (TorusScheme.filtered s m z) y ∂volume48

theorem physical {x : Phase} (coupling : B ≠ 0) (hx : x.fst ∈ A.region) :
    LegendreFlow.energy (system s C) x = ∫ y, density s B A.tetrad x y ∂volume48 := by
  refine (hamiltonian (A.read x.fst hx)).trans (integral_congr_ae ?_)
  filter_upwards [detVolume A hx,momentumRead A coupling hx] with y hy hu
  change work s (A.frame x.fst) x.snd (TorusLegendre.velocity C x) y -
    localAction s (A.frame x.fst) B (TorusLegendre.velocity C x) y = _
  simp only [density,← hy,work,localAction,hu]
  rfl

theorem openPhase : IsOpen {x : Phase | x.fst ∈ A.region} :=
  A.openRegion.preimage (WithLp.fstL 2 ℝ H H).continuous

open Filter TorusEmbedding in
theorem eventuallyInside {U : ℝ → Phase} {Z : ∀ m, ℝ → Modes m} {T : ℝ}
    (cont : ContinuousOn U (Set.Icc (-T) T)) (ok : ∀ t, |t| ≤ T → (U t).fst ∈ A.region)
    (close : ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ t, |t| ≤ T →
      ‖embed s m (Z m t) - U t‖ < ε) :
    ∀ᶠ m in atTop, ∀ t, |t| ≤ T → (TorusScheme.filtered s m (Z m t)).fst ∈ A.region := by
  have k := isCompact_Icc.image_of_continuousOn cont
  obtain ⟨r,hr,inside⟩ := k.exists_cthickening_subset_open (openPhase A)
    (by rintro _ ⟨t,ht,rfl⟩; exact ok t (abs_le.mpr ht))
  filter_upwards [TorusScheme.uniform k (half_pos hr),close _ (half_pos hr)] with m h g
  intro t ht
  let y := TorusScheme.filtered s m (Z m t)
  have mem : U t ∈ U '' Set.Icc (-T) T := ⟨t,abs_le.mp ht,rfl⟩
  refine inside (Metric.mem_cthickening_of_dist_le y (U t) r _ mem ?_)
  have a := TorusScheme.nonexpansive m (embed s m (Z m t)) (U t)
  rw [dist_eq_norm (embed s m (Z m t)) _] at a
  exact (dist_triangle y (TorusModes.filter m (U t)) _).trans
    ((add_le_add (a.trans (g t ht).le) (h (U t) mem).le).trans_eq (add_halves r))
end Gravity.TorusDensity
