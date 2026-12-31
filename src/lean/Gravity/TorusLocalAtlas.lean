module
public import Gravity.TorusFamilies

/-! A single local frame function supplies the density at every
position. No velocity Hessian or lower order coefficients are inputs. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusLocalAtlas
variable {profile : TorusScheme.Profile} [TorusScheme.Coding profile]
open TorusModes TorusLocal TorusCoordinates TorusFrame TorusPhysical TorusRealization
open TorusDensityHessian TorusParseval Filter Set
open scoped Topology ContDiff

variable {s : ℕ} {C : TorusLegendre.Coefficients} {B : ℝ} {T : Slab}
  {A : TorusDensity.Atlas s C B} {hs : 3 ≤ s} {U V : ℝ → Phase}

structure Local (hs : 3 ≤ s) (A : TorusDensity.Atlas s C B) where
  frame : Components → Tetrad
  generate : ∀ x : Args, x.1 ∈ A.region → ∀ z,
    A.tetrad x.1 z = frame (sample hs x z (some none))
  smooth : ∀ x : Args, x.1 ∈ A.region → ∀ z,
    TorusSmoothDensity.SmoothAt frame (sample hs x z (some none))

variable (L : Local hs A)

theorem generated : Generated hs A L.frame :=
  fun x hx => Filter.Eventually.of_forall (L.generate x hx)

theorem regular {y : Phase} (hy : y.fst ∈ A.region) : Regular hs C B L.frame y :=
  fun z => (TorusSmoothDensity.density B (L.smooth (state C y) hy z)).of_le (by simp)

def frames (L : Local hs A) (q₀ : H) (h₀ : q₀ ∈ A.region) : Frames A where
  base := q₀
  inside := h₀
  basis q hq := by
    have e : A.tetrad q = fun z => L.frame (sample hs (q,0) z (some none)) :=
      funext (L.generate (q,0) hq)
    rw [e]
    exact continuous_matrix fun i j => continuous_iff_continuousAt.mpr fun z =>
      ((L.smooth (q,0) hq z).basis i j).continuousAt.comp
        (f := fun z => sample hs (q,0) z (some none)) (by fun_prop)
  coframe q hq := by
    have e : A.tetrad q = fun z => L.frame (sample hs (q,0) z (some none)) :=
      funext (L.generate (q,0) hq)
    rw [e]
    exact continuous_matrix fun i j => continuous_iff_continuousAt.mpr fun z =>
      ((L.smooth (q,0) hq z).inverse i j).continuousAt.comp
        (f := fun z => sample hs (q,0) z (some none)) (by fun_prop)

def samples (hs : 3 ≤ s) (C : TorusLegendre.Coefficients) (U : ℝ → Phase) (t : ℝ) :=
  sample hs (state C (U t))

theorem coefficients (Z : Frames A) (ref : Reference s C A U V T)
    (path : TorusFamilies.Smooth T.closed (samples hs C U)) :
    TorusSecond.SmoothDensity T.closed (fun t => select Z (U t)) B
      (fun t => TorusBlocks.potential (family hs C B L.frame (U t))) := by
  have inside (t : ℝ) (ht : t ∈ T.closed) : ∀ᶠ r in 𝓝 t, (U r).fst ∈ A.region :=
    (ref.derivative t ht).continuousAt
      ((TorusDensity.openPhase A).mem_nhds (ref.regular t ht))
  apply TorusFamilies.density (e := L.frame) (f := fun t => family hs C B L.frame (U t)) path
  · intro t ht
    filter_upwards [inside t ht] with r hr
    intro z
    exact ⟨(congrFun (selected Z hr) z).trans (L.generate (state C (U r)) hr z),
      L.smooth (state C (U r)) hr z⟩
  · intro t ht
    filter_upwards [inside t ht] with r hr
    exact TorusDensityHessian.value (regular L hr)

theorem identify (Z : Frames A) (nz : B ≠ 0) (ref : Reference s C A U V T)
    (t : ℝ) (ht : t ∈ T.closed) :
    TorusLagrangian.Represents (blocks Z nz (U t))
      (TorusBlocks.potential (family hs C B L.frame (U t))) s C (U t) :=
  TorusDensityHessian.represents Z nz (ref.regular t ht) (generated L)
    (regular L (ref.regular t ht))

open TorusEmbedding TorusLimit TorusScheme Realization SpinRealization GaugeVariation
open LocalVariation (path)

/-- The action, coefficient bounds, linearization and their connection
to the physical density are proved from the local atlas along a smooth
reference. Geometric variations and gauge propagation remain inputs. -/
theorem realization (n : ℕ) (hs : 3 ≤ 2*n) (C : TorusLegendre.Coefficients) {Y α : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {B g : ℝ}
    (A : TorusDensity.Atlas (2*n) C B) (L : Local hs A)
    (frames : α → LocalVariation.Input (TorusLegendre.system (2*n) C) B)
    (base : α) (unit : 2*B*g^2 = 1) :
    ∃ D : ∀ m, Apparatus (2*n) C m, (∀ m, SpinDecode.Observables (D m)) ∧
    (∀ m, 0 < m → TorusMeasurement.Logical (D m)) ∧
    ∀ (U V : ℝ → Phase) (T : Slab),
    T.lo < T.hi → Reference (2*n) C A U V T →
    TorusFamilies.Smooth T.closed (samples hs C U) →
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
  obtain ⟨D,obs,logical,limit⟩ := TorusSecond.realization n C (Y := Y) A frames base unit
  refine ⟨D,obs,logical,?_⟩
  intro U V T pt ref smooth
  have nz : B ≠ 0 := by intro eq; simp [eq] at unit
  let Z₀ := TorusLocalAtlas.frames L (U 0).fst (ref.regular 0 T.zero)
  exact limit U V T Z₀ _ nz pt ref (coefficients L Z₀ ref smooth) (identify L Z₀ nz ref)

end Gravity.TorusLocalAtlas
