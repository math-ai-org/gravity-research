module
public import Gravity.TorusTetrad
public import Gravity.TorusCoefficients

/-! The spatial density, Legendre coefficients and regular frame atlas
are computed from the field. No frame, inverse or Hessian is an input. -/
noncomputable section
@[expose] public section
namespace Gravity.TorusConcrete
variable {profile : TorusScheme.Profile} [TorusScheme.Coding profile]
open TorusModes TorusChain TorusTetrad TorusParseval TorusCoefficients Filter Set
open scoped Topology

variable {s : ℕ} (hs : 6 ≤ s) {B : ℝ} (nz : B ≠ 0)

def region (hs : 3 ≤ s) : Set H := {q | ∀ z, chart (position hs q z)}

theorem openRegion (hs : 3 ≤ s) : IsOpen (region hs) := by
  apply isOpen_iff_mem_nhds.mpr
  intro q h
  have c : Continuous (fun x : H × Torus => position hs x.1 x.2) := by fun_prop
  have a := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := q)
    (P := fun v z => chart (position hs v z)) (fun z _ =>
      (show Tendsto (fun x : H × Torus => position hs x.1 x.2)
        (𝓝 (q,z)) (𝓝 (position hs q z)) from c.continuousAt).eventually
          (TorusTetrad.regular (h z)).1)
  exact a.mono fun _ hq z => hq z (mem_univ _)

theorem flat (hs : 3 ≤ s) : (0 : H) ∈ region hs := by
  intro z
  rw [map_zero]
  exact TorusTetrad.flat

def model (B : ℝ) (hs : 6 ≤ s) := coefficients B hs localFrame

def atlas (nz : B ≠ 0) : TorusDensity.Atlas s (model B hs) B where
  region := region (order hs)
  openRegion := openRegion (order hs)
  tetrad := frames (order hs) localFrame
  orthonormal q h := by
    filter_upwards [positionRead (order hs) q] with z hz
    have p := (TorusOrthogonal.frameLaw (h z) (symmetry _)).1
    change TorusCoordinates.Orthonormal (localFrame (position (order hs) q z))
      (TorusLocal.metric (position (order hs) q z)) at p
    change TorusCoordinates.Orthonormal (localFrame (position (order hs) q z))
      (TorusLocal.metric (TorusFrame.read (s+1) q z))
    rwa [← hz]
  read q h := representation B hs nz (fun z => (regular (h z)).2)
    (fun z => (TorusOrthogonal.frameLaw (h z) (symmetry _)).2)
  smooth q h := smooth B hs fun z => (regular (h z)).2

def generated : TorusLocalAtlas.Local (order hs) (atlas hs nz) where
  frame := localFrame
  generate _ _ _ := rfl
  smooth _ h z := (TorusTetrad.regular (h z)).2


open TorusEmbedding TorusLimit TorusScheme TorusRealization Realization SpinRealization GaugeVariation
open LocalVariation (path)

/-- Spin and spatial limits for the concrete harmonic density. The
reference evolution, geometric variation and gauge system are inputs. -/
theorem realization (n : ℕ) (hs : 6 ≤ 2*n) {Y α : Type}
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {B g : ℝ} (nz : B ≠ 0)
    (frames : α → LocalVariation.Input (TorusLegendre.system (2*n) (model B hs)) B)
    (base : α) (unit : 2*B*g^2 = 1) :
    ∃ D : ∀ m, Apparatus (2*n) (model B hs) m, (∀ m, SpinDecode.Observables (D m)) ∧
    (∀ m, 0 < m → TorusMeasurement.Logical (D m)) ∧
    ∀ (U V : ℝ → Phase) (T : Slab),
    T.lo < T.hi → Reference (2*n) (model B hs) (atlas hs nz) U V T →
    TorusFamilies.Smooth T.closed (TorusLocalAtlas.samples (order hs) (model B hs) U) →
    (∀ a t, t ∈ T.core → U t ∈ (frames a).region) →
    Geometry (path (frames base) U V) (fun a => path (frames a) U V) T →
    Reduction Y (path (frames base) U V) T → HarmonicInitial.Data (path (frames base) U V) g →
    ∃ Z : ∀ m, ℝ → Modes m, (∀ m, Z m 0 = project (2*n) m (U 0)) ∧
      (∀ᶠ m in atTop, Trajectory (chart m) (domain (TorusLegendre.system (2*n) (model B hs)) (2*n) m)
        (restricted (resolution (2*n) (model B hs)) m) (Z m) T ∧
        Trajectory (chart m) (domain (TorusLegendre.system (2*n) (model B hs)) (2*n) m)
        (TorusDensity.hamiltonianAt (2*n) B (atlas hs nz).tetrad m) (Z m) T ∧
        ∀ t, t ∈ T.closed → SpinChart.Represents (chart m) (D m).o (D m).f
          (TorusDensity.hamiltonianAt (2*n) B (atlas hs nz).tetrad m) (Z m t)) ∧
      Spectral (2*n) U Z T ∧ Joint (2*n) (model B hs) D Z U T ∧ TorusOrders.All D U Z T ∧
      EinsteinLimit.Limit (resolution (2*n) (model B hs)) D Z U V T (frames base) g ∧
      ∀ t, t ∈ T.closed → ScalarExperiment.Recovery (resolution (2*n) (model B hs)) D Z t (U t) := by
  exact TorusLocalAtlas.realization n (order hs) (model B hs) (Y := Y)
    (atlas hs nz) (generated hs nz) frames base unit

end Gravity.TorusConcrete
