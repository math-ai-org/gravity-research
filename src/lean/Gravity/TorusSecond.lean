module
public import Gravity.TorusLagrangian

/-! The unweighted second variation of the Lagrangian suffices for
the Hamiltonian stability theorem at any even Sobolev order. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusSecond
variable {profile : TorusScheme.Profile} [TorusScheme.Coding profile]
open TorusModes TorusGraph TorusWave TorusPrincipal TorusMaterial TorusCharacteristics
open TorusOrbit TorusWaveOrbit TorusLagrangian TorusMultiplication
open scoped ContDiff

variable {I : Set ℝ} {e : ℝ → Chart} {B : ℝ} {p : ℝ → Potential}

structure SmoothDensity (I : Set ℝ) (e : ℝ → Chart) (B : ℝ) (p : ℝ → Potential) : Prop where
  coefficients : Coefficients I e B ∞
  mixed : ∀ i, RegularField I (fun t => E (e t) B i) ∞
  space : ∀ i j, RegularField I (fun t => F (e t) B i j) ∞
  time : Smooth I (fun t => (p t).time) ∞
  position : ∀ i, Smooth I (fun t => (p t).space i) ∞
  source : Smooth I (fun t => (p t).source) ∞

theorem first {m : ℝ → MatrixField} (h : RegularField I m ∞) : RegularField I m :=
  fun t ht => (h t ht).of_le (by simp)

theorem smooth (h : SmoothDensity I e B p) : Coefficients I e B :=
  ⟨first h.coefficients.lapse,first h.coefficients.kinetic,fun i => first (h.coefficients.shift i),
    fun i => first (h.coefficients.mixed i),fun i j => first (h.coefficients.spatial i j)⟩

theorem constitutive (hB : B ≠ 0) (h : SmoothDensity I e B p) :
    TorusConstitutive.Regular I (fun t => system (e t) hB)
      (fun t => coefficients (system (e t) hB) (p t)) := by
  let b := fun t => system (e t) hB
  have hs : Smooth I (fun t => speed (b t)) ∞ :=
    (h.coefficients.lapse.lift.comp ((proj none).comp (forwardSmooth hB h.coefficients))).add
      (smoothSum (fun i t => ((b t).shift i).comp (slot (d i))) fun i =>
        (h.coefficients.shift i).lift.comp (proj (d i)))
  have hf (i : Axis) : Smooth I (fun t => flux (b t) i) ∞ :=
    ((h.mixed i).lift.comp hs).add (smoothSum
      (fun j t => ((b t).spatial i j).comp (slot (d j))) fun j =>
        (h.space i j).lift.comp (proj (d j)))
  have hv : Smooth I (fun t => fixedField (b t) (p t)) ∞ := by
    have a := ((h.coefficients.kinetic.lift.inv (fun t => (b t).D.hessian)).comp h.time).scale (-1)
    simp only [neg_one_smul] at a
    exact a
  have hk (i : Axis) : Smooth I (fun t => fixedFlux (b t) (p t) i) ∞ :=
    ((h.mixed i).lift.comp hv).add (h.position i)
  have he := hs.add (hv.comp (proj (some none)))
  exact ⟨he,fun i => (hf i).add ((hk i).comp (proj (some none))),
    h.source.comp (restSmooth.add ((inclusion none).comp he)),hv,hk⟩

open TorusRealization TorusPhysical Set
variable {n : ℕ} {C : TorusLegendre.Coefficients} {T : Slab} {U V : ℝ → Phase}
  {A : TorusDensity.Atlas (2*n) C B}

theorem differential (Z : Frames A) (hB : B ≠ 0) (ref : Reference (2*n) C A U V T)
    (h : SmoothDensity T.closed (fun t => select Z (U t)) B p)
    (r : ∀ t, t ∈ T.closed → Represents (TorusPhysical.blocks Z hB (U t)) (p t) (2*n) C (U t)) :
    ∃ P J, Differential Z hB U P J T := by
  let b := fun t => TorusPhysical.blocks Z hB (U t)
  let l := fun t => TorusLagrangian.coefficients (b t) (p t)
  have a : TorusConstitutive.Regular T.closed b l := constitutive hB h
  refine ⟨fun t => TorusConstitutive.data (b t) (l t) n,
    fun t => TorusConstitutive.correction (b t) (l t) n,smooth h,?_,
    fun t _ => TorusConstitutive.matchRows _ _ _,?_⟩
  · intro t ht
    have reg := TorusDensity.regular A hB (ref.regular t ht)
    have law := TorusLagrangian.rows (p t) reg (select Z (U t)) hB (r t ht)
    exact TorusConstitutive.variation n a ht C _ law
      (fun x => spaceRow _ _ (r t ht) x (law x))
  · exact fun _ ht => ((TorusConstitutive.smoothRemainder n a).time ht).continuousAt.continuousWithinAt

open TorusEmbedding TorusLimit TorusScheme Realization SpinRealization Filter GaugeVariation
open LocalVariation (path)

/-- The variation is on independent positions and velocities. No
Hamiltonian Hessian, commutator estimate or trajectory is supplied. -/
theorem realization (n : ℕ) (C : TorusLegendre.Coefficients) {Y α : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {B g : ℝ}
    (A : TorusDensity.Atlas (2*n) C B) (frames : α → LocalVariation.Input (TorusLegendre.system (2*n) C) B)
    (base : α) (unit : 2*B*g^2 = 1) :
    ∃ D : ∀ m, Apparatus (2*n) C m, (∀ m, SpinDecode.Observables (D m)) ∧
    (∀ m, 0 < m → TorusMeasurement.Logical (D m)) ∧
    ∀ (U V : ℝ → Phase) (T : Slab) (Z₀ : Frames A) (p : ℝ → Potential) (hB : B ≠ 0),
    T.lo < T.hi → Reference (2*n) C A U V T →
    SmoothDensity T.closed (fun t => select Z₀ (U t)) B p →
    (∀ t, t ∈ T.closed → Represents (TorusPhysical.blocks Z₀ hB (U t)) (p t) (2*n) C (U t)) →
    (∀ a t, t ∈ T.core → U t ∈ (frames a).region) →
    Geometry (path (frames base) U V) (fun a => path (frames a) U V) T →
    Reduction Y (path (frames base) U V) T → HarmonicInitial.Data (path (frames base) U V) g →
    ∃ Z : ∀ m, ℝ → Modes m, (∀ m, Z m 0 = project (2*n) m (U 0)) ∧
      (∀ᶠ m in atTop, Trajectory (chart m) (domain (TorusLegendre.system (2*n) C) (2*n) m)
        (restricted (resolution (2*n) C) m) (Z m) T ∧
        Trajectory (chart m) (domain (TorusLegendre.system (2*n) C) (2*n) m)
        (TorusDensity.hamiltonianAt (2*n) B A.tetrad m) (Z m) T ∧
        ∀ t, t ∈ T.closed → SpinChart.Represents (chart m) (D m).o (D m).f
          (TorusDensity.hamiltonianAt (2*n) B A.tetrad m) (Z m t)) ∧
      Spectral (2*n) U Z T ∧ Joint (2*n) C D Z U T ∧ TorusOrders.All D U Z T ∧
      EinsteinLimit.Limit (resolution (2*n) C) D Z U V T (frames base) g ∧
      ∀ t, t ∈ T.closed → ScalarExperiment.Recovery (resolution (2*n) C) D Z t (U t) := by
  obtain ⟨D,obs,logical,limit⟩ := TorusPhysical.realization (2*n) C (Y := Y) A frames base unit
  refine ⟨D,obs,logical,?_⟩
  intro U V T Z₀ p hB pt ref h r
  obtain ⟨P,J,d⟩ := differential Z₀ hB ref h r
  exact limit U V T Z₀ P J hB pt ref d

end Gravity.TorusSecond
